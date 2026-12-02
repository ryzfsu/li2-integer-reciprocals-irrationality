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
def q11EdgeS003G018082F04U : Rat := ((34905989091838184196101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082F04LogArgument : Rat := ((1220682472608760545750425274214975479623602201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082F04AtanArgument : Rat := ((34905989091838184196101 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082F04U_exact : q11EdgeS003G018082X + frequencyEdge 4 = q11EdgeS003G018082F04U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 2 + (9 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (34905989091838184196101 : Int) * 5085978456903348245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G018082X + frequencyEdge 4) = N3.frac (34905989091838184196101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082F04U = N3.frac (34905989091838184196101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34905989091838184196101 : Int) * 5085978456903348245000 = (34905989091838184196101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X + frequencyEdge 4) = q11EdgeS003G018082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082F04LogArgument_exact : q11EdgeS003G018082F04U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082F04LogArgument := by
  have hBridge1 : q11EdgeS003G018082F04U = N3.frac (34905989091838184196101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34905989091838184196101 : Int) * (34905989091838184196101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (1218428074479526303092402774214975479623602201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082F04U * q11EdgeS003G018082F04U) = N3.frac (1218428074479526303092402774214975479623602201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04U ^ 2) = (q11EdgeS003G018082F04U * q11EdgeS003G018082F04U) := pow_two q11EdgeS003G018082F04U
  have hBridge8 : (q11EdgeS003G018082F04U ^ 2) = N3.frac (1218428074479526303092402774214975479623602201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1218428074479526303092402774214975479623602201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082F04U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082F04LogArgument = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 = (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082F04U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082F04AtanArgument_exact : q11EdgeS003G018082F04U / q11EdgeS003G018082Y = q11EdgeS003G018082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G018082F04U = N3.frac (34905989091838184196101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34905989091838184196101 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (34905989091838184196101 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082F04U / q11EdgeS003G018082Y) = N3.frac (34905989091838184196101) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082F04AtanArgument = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34905989091838184196101 : Int) * 1501465327350000000000 = (34905989091838184196101 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082F04U / q11EdgeS003G018082Y) = q11EdgeS003G018082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082F04LogK : Int := 6
def q11EdgeS003G018082F04LogDown : Rat := ((405362465815 : Rat) / 549755813888)
def q11EdgeS003G018082F04LogUp : Rat := ((810724931631 : Rat) / 1099511627776)
def q11EdgeS003G018082F04LogY : Rat := ((-144393348073 : Rat) / 955118279703)
theorem q11EdgeS003G018082F04LogK_exact : logRed q11EdgeS003G018082F04LogArgument = q11EdgeS003G018082F04LogK := by
  have hBridge1 : q11EdgeS003G018082F04LogArgument = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10625009952284724625042542145394898326762199 : Int) * 1220682472608760545750425274214975479623602201 + (501398489993523479514508343752360578390513820 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082F04LogArgument.num = (1220682472608760545750425274214975479623602201 : Int) ∧ q11EdgeS003G018082F04LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-10625009952284724625042542145394898326762199) (501398489993523479514508343752360578390513820) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1220682472608760545750425274214975479623602201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1220682472608760545750425274214975479623602201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1220682472608760545750425274214975479623602201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (827749659650718827567579439735826560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1220682472608760545750425274214975479623602201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082F04LogArgument / pow2z (5 : Int)) = N3.frac (1220682472608760545750425274214975479623602201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (827749659650718827567579439735826560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827749659650718827567579439735826560799999999 rfl
  have hInt41 : (4 : Int) * 827749659650718827567579439735826560800000000 < (1220682472608760545750425274214975479623602201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351048779223406326980958063701620195670806602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G018082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G018082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1220682472608760545750425274214975479623602201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G018082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G018082F04LogDown_exact : rdn (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK) = q11EdgeS003G018082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogArgument = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1655499319301437655135158879471653121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220682472608760545750425274214975479623602201 : Int) * 1 * (1655499319301437655135158879471653121600000000 : Int) = (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK) = N3.frac (1220682472608760545750425274214975479623602201) (1655499319301437655135158879471653121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1655499319301437655135158879471653121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (810724931630 : Int) * 1655499319301437655135158879471653121600000000 ≤ (1220682472608760545750425274214975479623602201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1521258535697011727515462624637099602206334976 rfl
  have hInt18 : (1220682472608760545750425274214975479623602201 : Int) * 1099511627776 < ((810724931630 : Int)+1) * 1655499319301437655135158879471653121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134240783604425927619696254834553519393665023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK)) = N3.frac (810724931630) 1099511627776 := root129_rdn_cert (810724931630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F04LogDown = N3.frac (405362465815) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810724931630 : Int) * 549755813888 = (405362465815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK)) = q11EdgeS003G018082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F04LogUp_exact : rup (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK) = q11EdgeS003G018082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G018082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogArgument = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1655499319301437655135158879471653121600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1220682472608760545750425274214975479623602201 : Int) * 1 * (1655499319301437655135158879471653121600000000 : Int) = (1220682472608760545750425274214975479623602201 : Int) * 25867176864084963361486857491744580025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK) = N3.frac (1220682472608760545750425274214975479623602201) (1655499319301437655135158879471653121600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1655499319301437655135158879471653121600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((810724931631 : Int)-1) * 1655499319301437655135158879471653121600000000 < (1220682472608760545750425274214975479623602201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1521258535697011727515462624637099602206334975 rfl
  have hInt18 : (1220682472608760545750425274214975479623602201 : Int) * 1099511627776 ≤ (810724931631 : Int) * 1655499319301437655135158879471653121600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134240783604425927619696254834553519393665024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK)) = N3.frac (810724931631) 1099511627776 := root129_rup_cert (810724931631 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F04LogUp = N3.frac (810724931631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810724931631 : Int) * 1099511627776 = (810724931631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082F04LogArgument / pow2z q11EdgeS003G018082F04LogK)) = q11EdgeS003G018082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F04LogY_exact : logCoordinate q11EdgeS003G018082F04LogDown = q11EdgeS003G018082F04LogY := by
  have hBridge1 : q11EdgeS003G018082F04LogDown = N3.frac (405362465815) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((405362465815 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-144393348073 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082F04LogDown - (1 : Rat)) = N3.frac (-144393348073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((405362465815 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (955118279703 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082F04LogDown + (1 : Rat)) = N3.frac (955118279703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-144393348073 : Int) * 549755813888 * (955118279703 : Int) = (-144393348073 : Int) * 549755813888 * (955118279703 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082F04LogDown - (1 : Rat)) / (q11EdgeS003G018082F04LogDown + (1 : Rat))) = N3.frac (-144393348073) (955118279703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082F04LogDown = ((q11EdgeS003G018082F04LogDown - (1 : Rat)) / (q11EdgeS003G018082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082F04LogDown = N3.frac (-144393348073) (955118279703) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt23 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-144393348073 : Int) * 955118279703 = (-144393348073 : Int) * 955118279703 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082F04LogDown = q11EdgeS003G018082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082F04LogH0 : Rat := ((3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236 : Rat) / 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855)
def q11EdgeS003G018082F04LogH1 : Rat := ((1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989 : Rat) / 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095)
def q11EdgeS003G018082F04LogH2 : Rat := ((943304731830450954077014652297307611771441498443971048745439528262717856 : Rat) / 4639413927006495954464843195082476094163659155284569872343970060540381455)
def q11EdgeS003G018082F04LogH3 : Rat := ((147936320521822140039594632362463900034469222697 : Rat) / 1017135479608591807757597781396262058404434860499)
def q11EdgeS003G018082F04LogH4 : Rat := ((126202532853834251293460 : Rat) / 1114973356716777728827811)
def q11EdgeS003G018082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F04LogP1 : Rat := ((20849438967730532813329 : Rat) / 912250928222818141768209)
def q11EdgeS003G018082F04LogP2 : Rat := ((434699105269120425699321257373636383560062241 : Rat) / 832201756043393297256216366596941684149083067681)
def q11EdgeS003G018082F04LogP3 : Rat := ((9063232464635596385714906521192753764281056145447950640564074410289 : Rat) / 759176824419244792548792522831677906317689679955656888201740555361153329)
def q11EdgeS003G018082F04LogP4 : Rat := ((188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081 : Rat) / 692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761)
def q11EdgeS003G018082F04LogP5 : Rat := ((3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649 : Rat) / 631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049)
def q11EdgeS003G018082F04LogP6 : Rat := ((82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521 : Rat) / 576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241)
theorem q11EdgeS003G018082F04LogH6_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 6 0 = q11EdgeS003G018082F04LogH6 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082F04LogH5_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 5 1 = q11EdgeS003G018082F04LogH5 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 912250928222818141768209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH6)) = q11EdgeS003G018082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 5 0 q11EdgeS003G018082F04LogH6 q11EdgeS003G018082F04LogH5 q11EdgeS003G018082F04LogH6_exact hBridge32
theorem q11EdgeS003G018082F04LogH4_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 4 2 = q11EdgeS003G018082F04LogH4 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH4 = N3.frac (126202532853834251293460) (1114973356716777728827811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10034760210450999559450299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (1 : Int) * (10034760210450999559450299 : Int) = (20849438967730532813329 : Int) * 912250928222818141768209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH5) = N3.frac (20849438967730532813329) (10034760210450999559450299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10034760210450999559450299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1114973356716777728827811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10034760210450999559450299 + (20849438967730532813329 : Int) * 9) * (1114973356716777728827811 : Int) = (126202532853834251293460 : Int) * 9 * 10034760210450999559450299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH5)) = N3.frac (126202532853834251293460) (1114973356716777728827811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1114973356716777728827811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1114973356716777728827811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126202532853834251293460 : Int) * 1114973356716777728827811 = (126202532853834251293460 : Int) * 1114973356716777728827811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH5)) = q11EdgeS003G018082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 4 1 q11EdgeS003G018082F04LogH5 q11EdgeS003G018082F04LogH4 q11EdgeS003G018082F04LogH5_exact hBridge32
theorem q11EdgeS003G018082F04LogH3_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 3 3 = q11EdgeS003G018082F04LogH3 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH3 = N3.frac (147936320521822140039594632362463900034469222697) (1017135479608591807757597781396262058404434860499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH4 = N3.frac (126202532853834251293460) (1114973356716777728827811) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1114973356716777728827811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (126202532853834251293460 : Int) * (1017135479608591807757597781396262058404434860499 : Int) = (2631252006309024645652092162997891690978528340 : Int) * 912250928222818141768209 * 1114973356716777728827811 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH4) = N3.frac (2631252006309024645652092162997891690978528340) (1017135479608591807757597781396262058404434860499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1017135479608591807757597781396262058404434860499 + (2631252006309024645652092162997891690978528340 : Int) * 7) * (1017135479608591807757597781396262058404434860499 : Int) = (147936320521822140039594632362463900034469222697 : Int) * 7 * 1017135479608591807757597781396262058404434860499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH4)) = N3.frac (147936320521822140039594632362463900034469222697) (1017135479608591807757597781396262058404434860499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147936320521822140039594632362463900034469222697 : Int) * 1017135479608591807757597781396262058404434860499 = (147936320521822140039594632362463900034469222697 : Int) * 1017135479608591807757597781396262058404434860499 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH4)) = q11EdgeS003G018082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 3 2 q11EdgeS003G018082F04LogH4 q11EdgeS003G018082F04LogH3 q11EdgeS003G018082F04LogH4_exact hBridge32
theorem q11EdgeS003G018082F04LogH2_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 2 4 = q11EdgeS003G018082F04LogH2 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH2 = N3.frac (943304731830450954077014652297307611771441498443971048745439528262717856) (4639413927006495954464843195082476094163659155284569872343970060540381455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH3 = N3.frac (147936320521822140039594632362463900034469222697) (1017135479608591807757597781396262058404434860499) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1017135479608591807757597781396262058404434860499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (927882785401299190892968639016495218832731831056913974468794012108076291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (147936320521822140039594632362463900034469222697 : Int) * (927882785401299190892968639016495218832731831056913974468794012108076291 : Int) = (3084389285830352636809202656162478587741933477411414855329103230928313 : Int) * 912250928222818141768209 * 1017135479608591807757597781396262058404434860499 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH3) = N3.frac (3084389285830352636809202656162478587741933477411414855329103230928313) (927882785401299190892968639016495218832731831056913974468794012108076291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (927882785401299190892968639016495218832731831056913974468794012108076291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4639413927006495954464843195082476094163659155284569872343970060540381455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 927882785401299190892968639016495218832731831056913974468794012108076291 + (3084389285830352636809202656162478587741933477411414855329103230928313 : Int) * 5) * (4639413927006495954464843195082476094163659155284569872343970060540381455 : Int) = (943304731830450954077014652297307611771441498443971048745439528262717856 : Int) * 5 * 927882785401299190892968639016495218832731831056913974468794012108076291 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH3)) = N3.frac (943304731830450954077014652297307611771441498443971048745439528262717856) (4639413927006495954464843195082476094163659155284569872343970060540381455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4639413927006495954464843195082476094163659155284569872343970060540381455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4639413927006495954464843195082476094163659155284569872343970060540381455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (943304731830450954077014652297307611771441498443971048745439528262717856 : Int) * 4639413927006495954464843195082476094163659155284569872343970060540381455 = (943304731830450954077014652297307611771441498443971048745439528262717856 : Int) * 4639413927006495954464843195082476094163659155284569872343970060540381455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH3)) = q11EdgeS003G018082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 2 3 q11EdgeS003G018082F04LogH3 q11EdgeS003G018082F04LogH2 q11EdgeS003G018082F04LogH3_exact hBridge32
theorem q11EdgeS003G018082F04LogH1_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 1 5 = q11EdgeS003G018082F04LogH1 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH1 = N3.frac (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989) (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH2 = N3.frac (943304731830450954077014652297307611771441498443971048745439528262717856) (4639413927006495954464843195082476094163659155284569872343970060540381455) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4639413927006495954464843195082476094163659155284569872343970060540381455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (943304731830450954077014652297307611771441498443971048745439528262717856 : Int) * (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) = (19667374434270404418686294041950075086529507137978117125129036910221440014753500635167443102624 : Int) * 912250928222818141768209 * 4639413927006495954464843195082476094163659155284569872343970060540381455 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH2) = N3.frac (19667374434270404418686294041950075086529507137978117125129036910221440014753500635167443102624) (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 + (19667374434270404418686294041950075086529507137978117125129036910221440014753500635167443102624 : Int) * 3) * (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) = (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989 : Int) * 3 * 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH2)) = N3.frac (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989) (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989 : Int) * 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 = (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989 : Int) * 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH2)) = q11EdgeS003G018082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 1 4 q11EdgeS003G018082F04LogH2 q11EdgeS003G018082F04LogH1 q11EdgeS003G018082F04LogH2_exact hBridge32
theorem q11EdgeS003G018082F04LogH0_exact : hsum (q11EdgeS003G018082F04LogY ^ 2) 0 6 = q11EdgeS003G018082F04LogH0 := by
  have hBridge1 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt2 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge6 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge8 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F04LogH0 = N3.frac (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236) (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F04LogH1 = N3.frac (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989) (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095) := rfl
  have hInt19 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20849438967730532813329 : Int) * (1430437261541452333284664829054644779988820786909193560687174651541712780784918296459047793823989 : Int) * (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) = (29823814381676108120322869738613302193224170449564121205366627263331845670298147061046611408234892439638072435219149381 : Int) * 912250928222818141768209 * 4232309661321545786597935605038084114706873839313646330686136843894474022310494387471641052164095 := rfl
  have hBridge23 : ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH1) = N3.frac (29823814381676108120322869738613302193224170449564121205366627263331845670298147061046611408234892439638072435219149381) (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 + (29823814381676108120322869738613302193224170449564121205366627263331845670298147061046611408234892439638072435219149381 : Int) * 1) * (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) = (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236 : Int) * 1 * 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH1)) = N3.frac (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236) (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236 : Int) * 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 = (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236 : Int) * 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F04LogY ^ 2) * q11EdgeS003G018082F04LogH1)) = q11EdgeS003G018082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 0 5 q11EdgeS003G018082F04LogH1 q11EdgeS003G018082F04LogH0 q11EdgeS003G018082F04LogH1_exact hBridge32
theorem q11EdgeS003G018082F04LogP0_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F04LogP0 := by
  have hBridge1 : q11EdgeS003G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082F04LogP1_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F04LogP1 := by
  have hBridge1 : q11EdgeS003G018082F04LogP1 = N3.frac (20849438967730532813329) (912250928222818141768209) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20849438967730532813329 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 1 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP0 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20849438967730532813329 : Int) * 912250928222818141768209 = (20849438967730532813329 : Int) * 912250928222818141768209 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP0 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 0 q11EdgeS003G018082F04LogP0 q11EdgeS003G018082F04LogP1 q11EdgeS003G018082F04LogP0_exact hBridge19
theorem q11EdgeS003G018082F04LogP2_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F04LogP2 := by
  have hBridge1 : q11EdgeS003G018082F04LogP2 = N3.frac (434699105269120425699321257373636383560062241) (832201756043393297256216366596941684149083067681) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP1 = N3.frac (20849438967730532813329) (912250928222818141768209) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (832201756043393297256216366596941684149083067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20849438967730532813329 : Int) * (20849438967730532813329 : Int) * (832201756043393297256216366596941684149083067681 : Int) = (434699105269120425699321257373636383560062241 : Int) * 912250928222818141768209 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP1 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (434699105269120425699321257373636383560062241) (832201756043393297256216366596941684149083067681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (832201756043393297256216366596941684149083067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (832201756043393297256216366596941684149083067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (434699105269120425699321257373636383560062241 : Int) * 832201756043393297256216366596941684149083067681 = (434699105269120425699321257373636383560062241 : Int) * 832201756043393297256216366596941684149083067681 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP1 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 1 q11EdgeS003G018082F04LogP1 q11EdgeS003G018082F04LogP2 q11EdgeS003G018082F04LogP1_exact hBridge19
theorem q11EdgeS003G018082F04LogP3_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F04LogP3 := by
  have hBridge1 : q11EdgeS003G018082F04LogP3 = N3.frac (9063232464635596385714906521192753764281056145447950640564074410289) (759176824419244792548792522831677906317689679955656888201740555361153329) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP2 = N3.frac (434699105269120425699321257373636383560062241) (832201756043393297256216366596941684149083067681) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (832201756043393297256216366596941684149083067681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (759176824419244792548792522831677906317689679955656888201740555361153329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (434699105269120425699321257373636383560062241 : Int) * (20849438967730532813329 : Int) * (759176824419244792548792522831677906317689679955656888201740555361153329 : Int) = (9063232464635596385714906521192753764281056145447950640564074410289 : Int) * 832201756043393297256216366596941684149083067681 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP2 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (9063232464635596385714906521192753764281056145447950640564074410289) (759176824419244792548792522831677906317689679955656888201740555361153329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (759176824419244792548792522831677906317689679955656888201740555361153329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (759176824419244792548792522831677906317689679955656888201740555361153329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9063232464635596385714906521192753764281056145447950640564074410289 : Int) * 759176824419244792548792522831677906317689679955656888201740555361153329 = (9063232464635596385714906521192753764281056145447950640564074410289 : Int) * 759176824419244792548792522831677906317689679955656888201740555361153329 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP2 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 2 q11EdgeS003G018082F04LogP2 q11EdgeS003G018082F04LogP3 q11EdgeS003G018082F04LogP2_exact hBridge19
theorem q11EdgeS003G018082F04LogP4_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F04LogP4 := by
  have hBridge1 : q11EdgeS003G018082F04LogP4 = N3.frac (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081) (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP3 = N3.frac (9063232464635596385714906521192753764281056145447950640564074410289) (759176824419244792548792522831677906317689679955656888201740555361153329) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (759176824419244792548792522831677906317689679955656888201740555361153329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9063232464635596385714906521192753764281056145447950640564074410289 : Int) * (20849438967730532813329 : Int) * (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 : Int) = (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081 : Int) * 759176824419244792548792522831677906317689679955656888201740555361153329 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP3 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081) (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081 : Int) * 692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 = (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081 : Int) * 692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP3 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 3 q11EdgeS003G018082F04LogP3 q11EdgeS003G018082F04LogP4 q11EdgeS003G018082F04LogP3_exact hBridge19
theorem q11EdgeS003G018082F04LogP5_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F04LogP5 := by
  have hBridge1 : q11EdgeS003G018082F04LogP5 = N3.frac (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649) (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP4 = N3.frac (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081) (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188963312121773841449853702904172666538896575506926316612662719868555823277898319793942081 : Int) * (20849438967730532813329 : Int) * (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 : Int) = (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649 : Int) * 692559762761707492352389462642595582406579355524051217748640574455459385468989990677177626717761 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP4 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649) (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649 : Int) * 631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 = (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649 : Int) * 631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP4 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 4 q11EdgeS003G018082F04LogP4 q11EdgeS003G018082F04LogP5 q11EdgeS003G018082F04LogP4_exact hBridge19
theorem q11EdgeS003G018082F04LogP6_exact : (q11EdgeS003G018082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F04LogP6 := by
  have hBridge1 : q11EdgeS003G018082F04LogP6 = N3.frac (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521) (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241) := rfl
  have hBridge2 : q11EdgeS003G018082F04LogP5 = N3.frac (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649) (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049) := rfl
  have hBridge3 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hInt4 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge8 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge10 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge9.trans hBridge8
  have hInt11 : (631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3939779043223138879106144942411739878490420678336811220494268313656228786196352009239132240287940963004210797649 : Int) * (20849438967730532813329 : Int) * (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 : Int) = (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521 : Int) * 631788286429142382165015522536268840345651342176309677642550528040760079073198808851023400316158447992375385145525460049 * 912250928222818141768209 := rfl
  have hBridge15 : (q11EdgeS003G018082F04LogP5 * (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521) (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521 : Int) * 576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 = (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521 : Int) * 576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 := rfl
  have hBridge19 : (q11EdgeS003G018082F04LogP5 * (q11EdgeS003G018082F04LogY ^ 2)) = q11EdgeS003G018082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04LogY ^ 2) 5 q11EdgeS003G018082F04LogP5 q11EdgeS003G018082F04LogP6 q11EdgeS003G018082F04LogP5_exact hBridge19
def q11EdgeS003G018082F04LogPositive : QI := ⟨((132428977977 : Rat) / 34359738368), ((4237727295363 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F04LogPositive_exact : logPos q11EdgeS003G018082F04LogArgument q11EdgeS003G018082F04LogK = q11EdgeS003G018082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082F04LogArgument q11EdgeS003G018082F04LogK q11EdgeS003G018082F04LogDown q11EdgeS003G018082F04LogUp q11EdgeS003G018082F04LogY q11EdgeS003G018082F04LogH0 q11EdgeS003G018082F04LogP6 q11EdgeS003G018082F04LogPositive
    q11EdgeS003G018082F04LogDown_exact q11EdgeS003G018082F04LogUp_exact q11EdgeS003G018082F04LogY_exact q11EdgeS003G018082F04LogH0_exact q11EdgeS003G018082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04LogDown = N3.frac (405362465815) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082F04LogUp = N3.frac (810724931631) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082F04LogY = N3.frac (-144393348073) (955118279703) := rfl
  have hBridge7 : q11EdgeS003G018082F04LogH0 = N3.frac (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236) (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855) := rfl
  have hBridge8 : q11EdgeS003G018082F04LogP6 = N3.frac (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521) (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (405362465815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405362465814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (955118279703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955118279702 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-144393348073 : Int) * 1 < (0 : Int) * 955118279703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144393348072 rfl
  have hBridge16 : q11EdgeS003G018082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082F04LogY) = N3.frac (144393348073) (955118279703) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144393348073) (955118279703))
  have hInt18 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-144393348073 : Int) * (3890752231448657332462084396349145104305537928193678817909842076401310106673179756706189613340314296837487648324541405236 : Int) * (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) = (-561798741221367435234701434317144199481973429007173145712823013270275429466073204663774292832585286466473597119363722394342292710228 : Int) * 955118279703 * 3860928417066981224341761526610531802112313757744114696704475449137978261002881609645143001932079404397849575889322255855 := rfl
  have hBridge22 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0) = N3.frac (-561798741221367435234701434317144199481973429007173145712823013270275429466073204663774292832585286466473597119363722394342292710228) (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-561798741221367435234701434317144199481973429007173145712823013270275429466073204663774292832585286466473597119363722394342292710228 : Int) * (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) = (-1123597482442734870469402868634288398963946858014346291425646026540550858932146409327548585665170572932947194238727444788684585420456 : Int) * 1 * 3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) = N3.frac (-1123597482442734870469402868634288398963946858014346291425646026540550858932146409327548585665170572932947194238727444788684585420456) (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (550481895894058021806785622562383158958456982797435952672477402263390896703051183800846313495450950644706109416101332309567766758259533136903017475274154423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144393348073 : Int) * (82142182708024626890428796028732792062457715050849432242818134044428006670283998700023603626231668690471713938321340210262883109063521 : Int) * (550481895894058021806785622562383158958456982797435952672477402263390896703051183800846313495450950644706109416101332309567766758259533136903017475274154423 : Int) = (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 955118279703 * 576349450735288836347228541115881517491083715298892422115770260026616456268595624944608131784473401330665254999945046643386875195546917047782241 := rfl
  have hBridge32 : ((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) = N3.frac (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033) (550481895894058021806785622562383158958456982797435952672477402263390896703051183800846313495450950644706109416101332309567766758259533136903017475274154423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (955118279703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-144393348073 : Int) * (-144393348073 : Int) * (912250928222818141768209 : Int) = (20849438967730532813329 : Int) * 955118279703 * 955118279703 := rfl
  have hBridge37 : (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) = N3.frac (20849438967730532813329) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082F04LogY ^ 2) = (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogY) := pow_two q11EdgeS003G018082F04LogY
  have hBridge39 : (q11EdgeS003G018082F04LogY ^ 2) = N3.frac (20849438967730532813329) (912250928222818141768209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 912250928222818141768209 - (20849438967730532813329 : Int) * 1) * (912250928222818141768209 : Int) = (891401489255087608954880 : Int) * 1 * 912250928222818141768209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2)) = N3.frac (891401489255087608954880) (912250928222818141768209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (550481895894058021806785622562383158958456982797435952672477402263390896703051183800846313495450950644706109416101332309567766758259533136903017475274154423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (912250928222818141768209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (537900665953691845018154771904708036295411821947084654194171399940912580240653413526114776339099819952267839075135946629224340126025888850379994268287631360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (891401489255087608954880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 912250928222818141768209 * (537900665953691845018154771904708036295411821947084654194171399940912580240653413526114776339099819952267839075135946629224340126025888850379994268287631360 : Int) = (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 550481895894058021806785622562383158958456982797435952672477402263390896703051183800846313495450950644706109416101332309567766758259533136903017475274154423 * (891401489255087608954880 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))) = N3.frac (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033) (537900665953691845018154771904708036295411821947084654194171399940912580240653413526114776339099819952267839075135946629224340126025888850379994268287631360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (537900665953691845018154771904708036295411821947084654194171399940912580240653413526114776339099819952267839075135946629224340126025888850379994268287631360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * (268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 : Int) = (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 1 * 537900665953691845018154771904708036295411821947084654194171399940912580240653413526114776339099819952267839075135946629224340126025888850379994268287631360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2)))) = N3.frac (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033) (268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G018082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G018082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((810724931631 : Int) * 549755813888 - (405362465815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810724931630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (405362465815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (810724931630 : Int) = (1 : Int) * 1099511627776 * (405362465815 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) / q11EdgeS003G018082F04LogDown) = N3.frac (1) (810724931630) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1123597482442734870469402868634288398963946858014346291425646026540550858932146409327548585665170572932947194238727444788684585420456 : Int) * 268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 - (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065) * (591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496 : Int) = (-180283764477183509393002487827132831113552794538165664605804184843218198633413400430104412497731031413798548117183233824487569713954399566751154901799823623 : Int) * 3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 * 268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) = N3.frac (-180283764477183509393002487827132831113552794538165664605804184843218198633413400430104412497731031413798548117183233824487569713954399566751154901799823623) (591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-180283764477183509393002487827132831113552794538165664605804184843218198633413400430104412497731031413798548117183233824487569713954399566751154901799823623 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496) * (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Int) = (1087421805239581288367802873173928083651432801728573417280066260048755990453037215190420657364230305733841744664153896402818549659535699613872468714601693970521619676281421 : Int) * 591690732549061029519970249095178839924953004141793119613588539935003838264718754878726253973009801947494622982649541292146774138628477735417993695116394496 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogK : Rat) * L2.lo)) = N3.frac (1087421805239581288367802873173928083651432801728573417280066260048755990453037215190420657364230305733841744664153896402818549659535699613872468714601693970521619676281421) (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1123597482442734870469402868634288398963946858014346291425646026540550858932146409327548585665170572932947194238727444788684585420456 : Int) * 268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 + (11860784779235761680845640777199134153383588405181552964151667883513464413331883170054787711718254330558898289256918930304339487599521408819945033 : Int) * 3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065) * (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) = (-901418822124980281821825682157060058469383021316389378115026759004754299729770785057220632747449827411191145313620406758785632103076529106566303514960327389 : Int) * 3687643307765442011916703977836922191315485537889538323189098194361664070932483814530044556294796885978070939515977619338818819411065 * 268950332976845922509077385952354018147705910973542327097085699970456290120326706763057388169549909976133919537567973314612170063012944425189997134143815680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) = N3.frac (-901418822124980281821825682157060058469383021316389378115026759004754299729770785057220632747449827411191145313620406758785632103076529106566303514960327389) (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810724931630 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-901418822124980281821825682157060058469383021316389378115026759004754299729770785057220632747449827411191145313620406758785632103076529106566303514960327389 : Int) * 810724931630 + (1 : Int) * 2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480) * (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) = (-901418822121331135795445073478109654047026433624946946359958117119884598698944698938125869742851994737696595501341466575092779328657240127270081117526160093 : Int) * 2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 * 810724931630 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) / q11EdgeS003G018082F04LogDown)) = N3.frac (-901418822121331135795445073478109654047026433624946946359958117119884598698944698938125869742851994737696595501341466575092779328657240127270081117526160093) (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-901418822121331135795445073478109654047026433624946946359958117119884598698944698938125869742851994737696595501341466575092779328657240127270081117526160093 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480) * (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Int) = (1087421805264814214849747728638293693049925295027937196526092432421617870570122668167643701558808927119192728541694961295183996506554346230355212608762137500991756300699059 : Int) * 2958453662745305147599851245475894199624765020708965598067942699675019191323593774393631269865049009737473114913247706460733870693142388677089968475581972480 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) / q11EdgeS003G018082F04LogDown)) + ((q11EdgeS003G018082F04LogK : Rat) * L2.hi)) = N3.frac (1087421805264814214849747728638293693049925295027937196526092432421617870570122668167643701558808927119192728541694961295183996506554346230355212608762137500991756300699059) (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4237727295264 : Int) * 282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 ≤ (1087421805239581288367802873173928083651432801728573417280066260048755990453037215190420657364230305733841744664153896402818549659535699613872468714601693970521619676281421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150843673801862794362339813412992131358647021844135995469943894233641337092140620756472536370835649103338460935557685796661672567239427864938083604158610068175382376349696 rfl
  have hInt115 : (1087421805239581288367802873173928083651432801728573417280066260048755990453037215190420657364230305733841744664153896402818549659535699613872468714601693970521619676281421 : Int) * 1099511627776 < ((4237727295264 : Int)+1) * 282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131296453641956742571544926031348975020362703794154943676855450751845570039397176636718922318381823901715356328355250076439931006859386973193817991489389931824617623650303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogK : Rat) * L2.lo))) = N3.frac (4237727295264) 1099511627776 := root129_rdn_cert (4237727295264 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4237727295363 : Int)-1) * 282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 < (1087421805264814214849747728638293693049925295027937196526092432421617870570122668167643701558808927119192728541694961295183996506554346230355212608762137500991756300699059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245007254022873280735314900798249254315935693264986724267734300812320310078251250822836458644787738886372877161268668055783516219012104611286054328002784538726487801462783 rfl
  have hInt119 : (1087421805264814214849747728638293693049925295027937196526092432421617870570122668167643701558808927119192728541694961295183996506554346230355212608762137500991756300699059 : Int) * 1099511627776 ≤ (4237727295363 : Int) * 282140127443819536933884739444341106379009725638290939146799344985486907131537797393191458689217473005053817263912935873101603574098814838131901595648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37132873420946256198569838646091852063074032373304214879065044173166597053286546570355000044429734118680940102644267817318087355086710226845847267645215461273512198537216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) / q11EdgeS003G018082F04LogDown)) + ((q11EdgeS003G018082F04LogK : Rat) * L2.hi))) = N3.frac (4237727295363) 1099511627776 := root129_rup_cert (4237727295363 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082F04LogPositive.lo = N3.frac (132428977977) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G018082F04LogPositive.hi = N3.frac (4237727295363) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4237727295264 : Int) * 34359738368 = (132428977977 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogK : Rat) * L2.lo))) = q11EdgeS003G018082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4237727295363 : Int) * 1099511627776 = (4237727295363 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082F04LogY * q11EdgeS003G018082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082F04LogY) * q11EdgeS003G018082F04LogP6) / ((1 : Rat) - (q11EdgeS003G018082F04LogY ^ 2))))) + ((q11EdgeS003G018082F04LogUp - q11EdgeS003G018082F04LogDown) / q11EdgeS003G018082F04LogDown)) + ((q11EdgeS003G018082F04LogK : Rat) * L2.hi))) = q11EdgeS003G018082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082F04LogValue : QI := ⟨((132428977977 : Rat) / 34359738368), ((4237727295363 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F04LogValue_exact : logI q11EdgeS003G018082F04LogArgument = q11EdgeS003G018082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082F04LogArgument q11EdgeS003G018082F04LogK q11EdgeS003G018082F04LogPositive q11EdgeS003G018082F04LogValue q11EdgeS003G018082F04LogK_exact q11EdgeS003G018082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04LogArgument = N3.frac (1220682472608760545750425274214975479623602201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (1220682472608760545750425274214975479623602201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220682472608760545750425274214975479623602200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F04LogPositive.lo = N3.frac (132428977977) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G018082F04LogPositive.hi = N3.frac (4237727295363) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082F04LogValue.lo = N3.frac (132428977977) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G018082F04LogValue.hi = N3.frac (4237727295363) (1099511627776) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (132428977977 : Int) * 34359738368 = (132428977977 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G018082F04LogPositive.lo = q11EdgeS003G018082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4237727295363 : Int) * 1099511627776 = (4237727295363 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082F04LogPositive.hi = q11EdgeS003G018082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082F04AtanMagnitude : Rat := ((34905989091838184196101 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082F04AtanReduced : Rat := ((1501465327350000000000 : Rat) / 34905989091838184196101)
def q11EdgeS003G018082F04AtanRatio : Rat := ((1501465327350000000000 : Rat) / 34905989091838184196101)
def q11EdgeS003G018082F04AtanDown : Rat := ((47294995187 : Rat) / 1099511627776)
def q11EdgeS003G018082F04AtanUp : Rat := ((11823748797 : Rat) / 274877906944)
def q11EdgeS003G018082F04AtanIndex : Nat := 0
theorem q11EdgeS003G018082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082F04AtanArgument = q11EdgeS003G018082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082F04AtanArgument = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (34905989091838184196101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34905989091838184196101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082F04AtanMagnitude = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34905989091838184196101 : Int) * 1501465327350000000000 = (34905989091838184196101 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082F04AtanArgument = q11EdgeS003G018082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082F04AtanMagnitude = q11EdgeS003G018082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G018082F04AtanMagnitude = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (34905989091838184196101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33404523764488184196100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (34905989091838184196101 : Int) = (1501465327350000000000 : Int) * 1 * (34905989091838184196101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082F04AtanMagnitude) = N3.frac (1501465327350000000000) (34905989091838184196101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082F04AtanReduced = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hInt14 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 34905989091838184196101 = (1501465327350000000000 : Int) * 34905989091838184196101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082F04AtanMagnitude) = q11EdgeS003G018082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082F04AtanIndex_exact : atIdx q11EdgeS003G018082F04AtanReduced = q11EdgeS003G018082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G018082F04AtanReduced = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34905989091838184196101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34905989091838184196100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1501465327350000000000 : Int) * 8 < (1 : Int) * 34905989091838184196101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22894266473038184196100 rfl
  have hBridge13 : q11EdgeS003G018082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082F04AtanIndex]
theorem q11EdgeS003G018082F04AtanRatio_exact : (q11EdgeS003G018082F04AtanReduced - (q11EdgeS003G018082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082F04AtanReduced * ((q11EdgeS003G018082F04AtanIndex : Rat) / 4)) = q11EdgeS003G018082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G018082F04AtanReduced = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 1 - (0 : Int) * 34905989091838184196101) * (34905989091838184196101 : Int) = (1501465327350000000000 : Int) * 34905989091838184196101 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082F04AtanReduced - ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1501465327350000000000) (34905989091838184196101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34905989091838184196101 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082F04AtanReduced * ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082F04AtanReduced * ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1501465327350000000000 : Int) * 1 * (34905989091838184196101 : Int) = (1501465327350000000000 : Int) * 34905989091838184196101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F04AtanReduced - ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F04AtanReduced * ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1501465327350000000000) (34905989091838184196101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082F04AtanRatio = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hInt35 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34905989091838184196101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1501465327350000000000 : Int) * 34905989091838184196101 = (1501465327350000000000 : Int) * 34905989091838184196101 := rfl
  have hBridge38 : ((q11EdgeS003G018082F04AtanReduced - ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F04AtanReduced * ((q11EdgeS003G018082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082F04AtanDown_exact : rdn q11EdgeS003G018082F04AtanRatio = q11EdgeS003G018082F04AtanDown := by
  have hBridge1 : q11EdgeS003G018082F04AtanRatio = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hInt2 : 0 < (34905989091838184196101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47294995187 : Int) * 34905989091838184196101 ≤ (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27861769936183740834113 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 < ((47294995187 : Int)+1) * 34905989091838184196101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7044219155654443361987 rfl
  have hBridge5 : (rdn q11EdgeS003G018082F04AtanRatio) = N3.frac (47294995187) 1099511627776 := root129_rdn_cert (47294995187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47294995187 : Int) * 1099511627776 = (47294995187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082F04AtanRatio) = q11EdgeS003G018082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082F04AtanUp_exact : rup q11EdgeS003G018082F04AtanRatio = q11EdgeS003G018082F04AtanUp := by
  have hBridge1 : q11EdgeS003G018082F04AtanRatio = N3.frac (1501465327350000000000) (34905989091838184196101) := rfl
  have hInt2 : 0 < (34905989091838184196101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47294995188 : Int)-1) * 34905989091838184196101 < (1501465327350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27861769936183740834112 rfl
  have hInt4 : (1501465327350000000000 : Int) * 1099511627776 ≤ (47294995188 : Int) * 34905989091838184196101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7044219155654443361988 rfl
  have hBridge5 : (rup q11EdgeS003G018082F04AtanRatio) = N3.frac (47294995188) 1099511627776 := root129_rup_cert (47294995188 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F04AtanUp = N3.frac (11823748797) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47294995188 : Int) * 274877906944 = (11823748797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082F04AtanRatio) = q11EdgeS003G018082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082F04AtanH0 : Rat := ((812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183 : Rat) / (315 * 2 ^ 400))
def q11EdgeS003G018082F04AtanH1 : Rat := ((224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153 : Rat) / (315 * 2 ^ 320))
def q11EdgeS003G018082F04AtanH2 : Rat := ((111164466465689478950662437369777328615185725415650748520183588295718896183 : Rat) / (315 * 2 ^ 240))
def q11EdgeS003G018082F04AtanH3 : Rat := ((13134614374384482004025664581151268799706112353389 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G018082F04AtanH4 : Rat := ((1207095696966661431207565 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G018082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F04AtanP1 : Rat := ((2236816569738353164969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082F04AtanP2 : Rat := ((5003348366656052947897664538941739328770961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082F04AtanP3 : Rat := ((11191572530709584459961763118230111323324895354148629695249665209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082F04AtanP4 : Rat := ((25033494878119792846176931482705805421794299335564919147986236591116016172702796863521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082F04AtanP5 : Rat := ((55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082F04AtanP6 : Rat := ((125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082F04AtanH6_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 6 0 = q11EdgeS003G018082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082F04AtanH5_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 5 1 = q11EdgeS003G018082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2236816569738353164969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH6)) = q11EdgeS003G018082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 5 0 q11EdgeS003G018082F04AtanH6 q11EdgeS003G018082F04AtanH5 q11EdgeS003G018082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_febd8efb20a5ea4c : q11EdgeS003G018082F04AtanH4 = N3.frac (1207095696966661431207565) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanH4_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 4 2 = q11EdgeS003G018082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH4 = N3.frac (1207095696966661431207565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_febd8efb20a5ea4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2236816569738353164969 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-203346960885304833179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH5) = N3.frac (-203346960885304833179) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-203346960885304833179 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207095696966661431207565 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH5)) = N3.frac (1207095696966661431207565) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207095696966661431207565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207095696966661431207565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH5)) = q11EdgeS003G018082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 4 1 q11EdgeS003G018082F04AtanH5 q11EdgeS003G018082F04AtanH4 q11EdgeS003G018082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6a83cd72c2727e6 : q11EdgeS003G018082F04AtanH3 = N3.frac (13134614374384482004025664581151268799706112353389) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanH3_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 3 3 = q11EdgeS003G018082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH3 = N3.frac (13134614374384482004025664581151268799706112353389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6a83cd72c2727e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH4 = N3.frac (1207095696966661431207565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_febd8efb20a5ea4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2236816569738353164969 : Int) * (1207095696966661431207565 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-2700051656234894258214130470754053885325790485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH4) = N3.frac (-2700051656234894258214130470754053885325790485) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-2700051656234894258214130470754053885325790485 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13134614374384482004025664581151268799706112353389 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH4)) = N3.frac (13134614374384482004025664581151268799706112353389) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13134614374384482004025664581151268799706112353389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13134614374384482004025664581151268799706112353389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH4)) = q11EdgeS003G018082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 3 2 q11EdgeS003G018082F04AtanH4 q11EdgeS003G018082F04AtanH3 q11EdgeS003G018082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_035bbc59c759ef15 : q11EdgeS003G018082F04AtanH2 = N3.frac (111164466465689478950662437369777328615185725415650748520183588295718896183) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanH2_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 2 4 = q11EdgeS003G018082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH2 = N3.frac (111164466465689478950662437369777328615185725415650748520183588295718896183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_035bbc59c759ef15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH3 = N3.frac (13134614374384482004025664581151268799706112353389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6a83cd72c2727e6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-2236816569738353164969 : Int) * (13134614374384482004025664581151268799706112353389 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-29379723069746762617061035405307576389152017502649168295520477143229941 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH3) = N3.frac (-29379723069746762617061035405307576389152017502649168295520477143229941) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-29379723069746762617061035405307576389152017502649168295520477143229941 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111164466465689478950662437369777328615185725415650748520183588295718896183 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH3)) = N3.frac (111164466465689478950662437369777328615185725415650748520183588295718896183) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111164466465689478950662437369777328615185725415650748520183588295718896183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111164466465689478950662437369777328615185725415650748520183588295718896183 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH3)) = q11EdgeS003G018082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 2 3 q11EdgeS003G018082F04AtanH3 q11EdgeS003G018082F04AtanH2 q11EdgeS003G018082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_584bd2bc9ab142bb : q11EdgeS003G018082F04AtanH1 = N3.frac (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanH1_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 1 5 = q11EdgeS003G018082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH1 = N3.frac (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_584bd2bc9ab142bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH2 = N3.frac (111164466465689478950662437369777328615185725415650748520183588295718896183) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_035bbc59c759ef15
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2236816569738353164969 : Int) * (111164466465689478950662437369777328615185725415650748520183588295718896183 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-248654520556577732172850565664628824118124085991816356443594794438349944343600567836857183413327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH2) = N3.frac (-248654520556577732172850565664628824118124085991816356443594794438349944343600567836857183413327) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-248654520556577732172850565664628824118124085991816356443594794438349944343600567836857183413327 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH2)) = N3.frac (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH2)) = q11EdgeS003G018082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 1 4 q11EdgeS003G018082F04AtanH2 q11EdgeS003G018082F04AtanH1 q11EdgeS003G018082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_64db04ca1dc46245 : q11EdgeS003G018082F04AtanH0 = N3.frac (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanH0_exact : hsum (-q11EdgeS003G018082F04AtanDown ^ 2) 0 6 = q11EdgeS003G018082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge8 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (-2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F04AtanH0 = N3.frac (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64db04ca1dc46245
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F04AtanH1 = N3.frac (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_584bd2bc9ab142bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-2236816569738353164969 : Int) * (224029984251138980919304428582138343209165850761456724487995774026894721262623657184574161944927153 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-501113980891169977561858689712461949574110678542505242191372080107977489939127840373048613774666309604935777091696503257 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH1) = N3.frac (-501113980891169977561858689712461949574110678542505242191372080107977489939127840373048613774666309604935777091696503257) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-501113980891169977561858689712461949574110678542505242191372080107977489939127840373048613774666309604935777091696503257 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH1)) = N3.frac (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F04AtanDown ^ 2)) * q11EdgeS003G018082F04AtanH1)) = q11EdgeS003G018082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F04AtanDown ^ 2) 0 5 q11EdgeS003G018082F04AtanH1 q11EdgeS003G018082F04AtanH0 q11EdgeS003G018082F04AtanH1_exact hBridge33
theorem q11EdgeS003G018082F04AtanP0_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b12939036a9463e : q11EdgeS003G018082F04AtanP1 = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP1_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP1 = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b12939036a9463e
  have hBridge2 : q11EdgeS003G018082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP0 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2236816569738353164969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2236816569738353164969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP0 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 0 q11EdgeS003G018082F04AtanP0 q11EdgeS003G018082F04AtanP1 q11EdgeS003G018082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4cc670242ad9fee3 : q11EdgeS003G018082F04AtanP2 = N3.frac (5003348366656052947897664538941739328770961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP2_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP2 = N3.frac (5003348366656052947897664538941739328770961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cc670242ad9fee3
  have hBridge2 : q11EdgeS003G018082F04AtanP1 = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b12939036a9463e
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2236816569738353164969 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5003348366656052947897664538941739328770961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP1 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (5003348366656052947897664538941739328770961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5003348366656052947897664538941739328770961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5003348366656052947897664538941739328770961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP1 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 1 q11EdgeS003G018082F04AtanP1 q11EdgeS003G018082F04AtanP2 q11EdgeS003G018082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cd3a2c3ba6cef9b : q11EdgeS003G018082F04AtanP3 = N3.frac (11191572530709584459961763118230111323324895354148629695249665209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP3_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP3 = N3.frac (11191572530709584459961763118230111323324895354148629695249665209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cd3a2c3ba6cef9b
  have hBridge2 : q11EdgeS003G018082F04AtanP2 = N3.frac (5003348366656052947897664538941739328770961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4cc670242ad9fee3
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5003348366656052947897664538941739328770961 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11191572530709584459961763118230111323324895354148629695249665209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP2 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (11191572530709584459961763118230111323324895354148629695249665209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11191572530709584459961763118230111323324895354148629695249665209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11191572530709584459961763118230111323324895354148629695249665209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP2 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 2 q11EdgeS003G018082F04AtanP2 q11EdgeS003G018082F04AtanP3 q11EdgeS003G018082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_96d4424d27e50c71 : q11EdgeS003G018082F04AtanP4 = N3.frac (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP4_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP4 = N3.frac (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96d4424d27e50c71
  have hBridge2 : q11EdgeS003G018082F04AtanP3 = N3.frac (11191572530709584459961763118230111323324895354148629695249665209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cd3a2c3ba6cef9b
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11191572530709584459961763118230111323324895354148629695249665209 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP3 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP3 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 3 q11EdgeS003G018082F04AtanP3 q11EdgeS003G018082F04AtanP4 q11EdgeS003G018082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8b3fa509dc4e881 : q11EdgeS003G018082F04AtanP5 = N3.frac (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP5_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP5 = N3.frac (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8b3fa509dc4e881
  have hBridge2 : q11EdgeS003G018082F04AtanP4 = N3.frac (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_96d4424d27e50c71
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25033494878119792846176931482705805421794299335564919147986236591116016172702796863521 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP4 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP4 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 4 q11EdgeS003G018082F04AtanP4 q11EdgeS003G018082F04AtanP5 q11EdgeS003G018082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a0244ab427a88e2b : q11EdgeS003G018082F04AtanP6 = N3.frac (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanP6_exact : (q11EdgeS003G018082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G018082F04AtanP6 = N3.frac (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0244ab427a88e2b
  have hBridge2 : q11EdgeS003G018082F04AtanP5 = N3.frac (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8b3fa509dc4e881
  have hBridge3 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47294995187 : Int) * (47294995187 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2236816569738353164969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F04AtanDown ^ 2) = (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanDown) := pow_two q11EdgeS003G018082F04AtanDown
  have hBridge10 : (q11EdgeS003G018082F04AtanDown ^ 2) = N3.frac (2236816569738353164969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55995336141838548378671228601991464451972011784629403050657108827444611846275329625946704646628016691195849 : Int) * (2236816569738353164969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F04AtanP5 * (q11EdgeS003G018082F04AtanDown ^ 2)) = N3.frac (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F04AtanP5 * (q11EdgeS003G018082F04AtanDown ^ 2)) = q11EdgeS003G018082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F04AtanDown ^ 2) 5 q11EdgeS003G018082F04AtanP5 q11EdgeS003G018082F04AtanP6 q11EdgeS003G018082F04AtanP5_exact hBridge19
def q11EdgeS003G018082F04AtanSeries : QI := ⟨((604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Rat) / (4095 * 2 ^ 520)), ((604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G018082F04AtanShifted : QI := ⟨((604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Rat) / (4095 * 2 ^ 520)), ((604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS003G018082F04AtanPositive : QI := ⟨((409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Rat) / (78105926513671875 * 2 ^ 520)), ((409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS003G018082F04AtanValue : QI := ⟨((419960741965 : Rat) / 274877906944), ((839921483931 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a21be70be2092574 : q11EdgeS003G018082F04AtanSeries.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0fa2bc1ee6d5105 : q11EdgeS003G018082F04AtanSeries.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanSeries_exact : atser q11EdgeS003G018082F04AtanRatio = q11EdgeS003G018082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082F04AtanRatio q11EdgeS003G018082F04AtanDown q11EdgeS003G018082F04AtanUp q11EdgeS003G018082F04AtanH0 q11EdgeS003G018082F04AtanP6 q11EdgeS003G018082F04AtanSeries
    q11EdgeS003G018082F04AtanDown_exact q11EdgeS003G018082F04AtanUp_exact q11EdgeS003G018082F04AtanH0_exact q11EdgeS003G018082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04AtanDown = N3.frac (47294995187) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082F04AtanUp = N3.frac (11823748797) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082F04AtanH0 = N3.frac (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64db04ca1dc46245
  have hBridge7 : q11EdgeS003G018082F04AtanP6 = N3.frac (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a0244ab427a88e2b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47294995187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47294995187 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (47294995187 : Int) * (812907597616485035764052680491236278464283214062662901299466325230196023445365848467965237669468750592704563394323763910183 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (38446460916747392438318394391447468585648066360498532633361715897430697595915116960746587239260835656128865723047478797251829285289221 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) = N3.frac (38446460916747392438318394391447468585648066360498532633361715897430697595915116960746587239260835656128865723047478797251829285289221) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47294995187 : Int) * (125251295710133332800149416034521739215725615678559098262876253092054089845445135888497261388028317993229086324793895226585013681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) = N3.frac (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat)) = N3.frac (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((38446460916747392438318394391447468585648066360498532633361715897430697595915116960746587239260835656128865723047478797251829285289221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) - ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat))) = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((38446460916747392438318394391447468585648066360498532633361715897430697595915116960746587239260835656128865723047478797251829285289221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5923759427776269721911335864233566282054612148230064291437792450765292047183993275719038946009480238909475136319534793508320496489224153347 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (604225950575788435788132462091030585474494250618304019555565442442583075792429240858001147072246739603981282864007286051379655602307751875529560066229722379953 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) + ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat))) = N3.frac (604225950575788435788132462091030585474494250618304019555565442442583075792429240858001147072246739603981282864007286051379655602307751875529560066229722379953) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11823748797 : Int) * 1099511627776 - (47294995187 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082F04AtanUp - q11EdgeS003G018082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((604225950575788435788132462091030585474494250618304019555565442442583075792429240858001147072246739603981282864007286051379655602307751875529560066229722379953 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) + ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F04AtanUp - q11EdgeS003G018082F04AtanDown)) = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082F04AtanSeries.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21be70be2092574
  have hBridge52 : q11EdgeS003G018082F04AtanSeries.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0fa2bc1ee6d5105
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) - ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat))) = q11EdgeS003G018082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanH0) + ((q11EdgeS003G018082F04AtanDown * q11EdgeS003G018082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F04AtanUp - q11EdgeS003G018082F04AtanDown)) = q11EdgeS003G018082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f71c75cc99da6625 : q11EdgeS003G018082F04AtanShifted.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e28e65430c85cd66 : q11EdgeS003G018082F04AtanShifted.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanShifted_exact : atanS q11EdgeS003G018082F04AtanReduced = q11EdgeS003G018082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082F04AtanReduced q11EdgeS003G018082F04AtanRatio q11EdgeS003G018082F04AtanIndex q11EdgeS003G018082F04AtanSeries q11EdgeS003G018082F04AtanShifted
    q11EdgeS003G018082F04AtanIndex_exact q11EdgeS003G018082F04AtanRatio_exact q11EdgeS003G018082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04AtanSeries.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21be70be2092574
  have hBridge5 : q11EdgeS003G018082F04AtanSeries.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0fa2bc1ee6d5105
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082F04AtanSeries.lo) = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082F04AtanSeries.hi) = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082F04AtanShifted.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71c75cc99da6625
  have hBridge17 : q11EdgeS003G018082F04AtanShifted.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e28e65430c85cd66
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082F04AtanSeries.lo) = q11EdgeS003G018082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082F04AtanSeries.hi) = q11EdgeS003G018082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7d3e3d7344a9e1a5 : q11EdgeS003G018082F04AtanPositive.lo = N3.frac (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c68cdd9073b2200 : q11EdgeS003G018082F04AtanPositive.hi = N3.frac (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F04AtanPositive_exact : atanP q11EdgeS003G018082F04AtanMagnitude = q11EdgeS003G018082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082F04AtanMagnitude q11EdgeS003G018082F04AtanReduced q11EdgeS003G018082F04AtanShifted q11EdgeS003G018082F04AtanPositive
    q11EdgeS003G018082F04AtanReduced_exact q11EdgeS003G018082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04AtanMagnitude = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (34905989091838184196101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33404523764488184196100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082F04AtanShifted.lo = N3.frac (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f71c75cc99da6625
  have hBridge24 : q11EdgeS003G018082F04AtanShifted.hi = N3.frac (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e28e65430c85cd66
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (604225950588571996101676450278538226130497266640344528949778499305351323542095138128468087286639393096026282485906777334321815723064611335936245594558980650673 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F04AtanShifted.hi) = N3.frac (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (604225950575788432056164022591980660670352656151157261861159789057642572186619996875867157346330975900986746878034735538410319721000831965287647278018505771343 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F04AtanShifted.lo) = N3.frac (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082F04AtanPositive.lo = N3.frac (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3e3d7344a9e1a5
  have hBridge46 : q11EdgeS003G018082F04AtanPositive.hi = N3.frac (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c68cdd9073b2200
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F04AtanShifted.hi) = q11EdgeS003G018082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F04AtanShifted.lo) = q11EdgeS003G018082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082F04AtanValue_exact : atanI q11EdgeS003G018082F04AtanArgument = q11EdgeS003G018082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082F04AtanArgument q11EdgeS003G018082F04AtanMagnitude q11EdgeS003G018082F04AtanPositive q11EdgeS003G018082F04AtanValue
    q11EdgeS003G018082F04AtanMagnitude_exact q11EdgeS003G018082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04AtanArgument = N3.frac (34905989091838184196101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (34905989091838184196101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34905989091838184196101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F04AtanPositive.lo = N3.frac (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d3e3d7344a9e1a5
  have hBridge10 : q11EdgeS003G018082F04AtanPositive.hi = N3.frac (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c68cdd9073b2200
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1679842967860 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30790660419747363737579016020313366310906181392168325544312674597480552869763325206646917864520182114800012916593402144114571006137942411570758322411859403646613522703450112 rfl
  have hInt13 : (409591176927995938962268681207590900830870367379571825209860071559163522705946368618781465950013138980290928385700353297433792678391421390950798982312172368733814294868031187 : Int) * 1099511627776 < ((1679842967860 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 237300030366946655416501220149867004255636802178758680714368888449592805055779520838292902696971368355857606513453767671540322304970071279496848087158034996353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS003G018082F04AtanPositive.lo) = N3.frac (1679842967860) 1099511627776 := root129_rdn_cert (1679842967860 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1679842967862 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30790740158642291153045630057597312628491410281263149575368033780588754813603924851463300993661882202977720252654179289201713284537449247577984232327836176898041201645584383 rfl
  have hInt17 : (409591176928239766097655926266263704374290621513173643869650388219718901438325346602561619763953986778231072732493407550105827266059536332639405905771942075848248091076036909 : Int) * 1099511627776 ≤ (1679842967862 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 237299950628051728001034606112583057938051573289663856683313529266484603111938921193476519567829668267679899177392990526453180026570564443489622177242058223101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS003G018082F04AtanPositive.hi) = N3.frac (1679842967862) 1099511627776 := root129_rup_cert (1679842967862 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082F04AtanValue.lo = N3.frac (419960741965) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G018082F04AtanValue.hi = N3.frac (839921483931) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679842967860 : Int) * 274877906944 = (419960741965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082F04AtanPositive.lo) = q11EdgeS003G018082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679842967862 : Int) * 549755813888 = (839921483931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082F04AtanPositive.hi) = q11EdgeS003G018082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082F04 : EV := ⟨⟨((7491914639503 : Rat) / 1099511627776), ((1872978659961 : Rat) / 274877906944)⟩, ⟨((132428977977 : Rat) / 68719476736), ((4237727295363 : Rat) / 2199023255552)⟩, ⟨((419960741965 : Rat) / 274877906944), ((839921483931 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G018082F04AtU_exact : edge q11EdgeS003G018082F04U q11EdgeS003G018082Y = q11EdgeS003G018082F04 := by
  refine q11Edge082_exact q11EdgeS003G018082F04U q11EdgeS003G018082Y q11EdgeS003G018082F04LogArgument q11EdgeS003G018082F04AtanArgument q11EdgeS003G018082F04LogValue q11EdgeS003G018082F04AtanValue q11EdgeS003G018082F04
    q11EdgeS003G018082F04LogArgument_exact q11EdgeS003G018082F04AtanArgument_exact q11EdgeS003G018082F04LogValue_exact q11EdgeS003G018082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F04U = N3.frac (34905989091838184196101) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (34905989091838184196101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34905989091838184196101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082F04LogValue.lo = N3.frac (132428977977) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G018082F04LogValue.hi = N3.frac (4237727295363) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (132428977977 : Int) * (68719476736 : Int) = (132428977977 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) = N3.frac (132428977977) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4237727295363 : Int) * (2199023255552 : Int) = (4237727295363 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) = N3.frac (4237727295363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082F04AtanValue.lo = N3.frac (419960741965) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G018082F04AtanValue.hi = N3.frac (839921483931) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((132428977977 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (63709501241 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) - (1 : Rat)) = N3.frac (63709501241) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349505778248966818322783928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34905989091838184196101 : Int) * (63709501241 : Int) * (349505778248966818322783928320000 : Int) = (2223843155364797259012683246861341 : Int) * 5085978456903348245000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) - (1 : Rat))) = N3.frac (2223843155364797259012683246861341) (349505778248966818322783928320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (419960741965 : Int) * (2184411114056042614517399552 : Int) = (985244520169730636316796875 : Int) * 1017195691380669649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.lo) = N3.frac (985244520169730636316796875) (2184411114056042614517399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (349505778248966818322783928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (349505778248966818322783928320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2223843155364797259012683246861341 : Int) * 2184411114056042614517399552 + (985244520169730636316796875 : Int) * 349505778248966818322783928320000) * (349505778248966818322783928320000 : Int) = (2381482278591954160823370746861341 : Int) * 349505778248966818322783928320000 * 2184411114056042614517399552 := rfl
  have hBridge57 : ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.lo)) = N3.frac (2381482278591954160823370746861341) (349505778248966818322783928320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4237727295363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2038704039811 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) - (1 : Rat)) = N3.frac (2038704039811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34905989091838184196101 : Int) * (2038704039811 : Int) * (11184184903966938186329085706240000 : Int) = (71162980975129205208497844134976911 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) - (1 : Rat))) = N3.frac (71162980975129205208497844134976911) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (839921483931 : Int) * (4368822228112085229034799104 : Int) = (1970489040341807312207578125 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.hi) = N3.frac (1970489040341807312207578125) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((71162980975129205208497844134976911 : Int) * 4368822228112085229034799104 + (1970489040341807312207578125 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (76207432918404231927749244134976911 : Int) * 11184184903966938186329085706240000 * 4368822228112085229034799104 := rfl
  have hBridge77 : ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.hi)) = N3.frac (76207432918404231927749244134976911) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (349505778248966818322783928320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7491914639503 : Int) * 349505778248966818322783928320000 ≤ (2381482278591954160823370746861341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13337386731808873758893451247616 rfl
  have hInt80 : (2381482278591954160823370746861341 : Int) * 1099511627776 < ((7491914639503 : Int)+1) * 349505778248966818322783928320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336168391517157944563890477072383 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.lo))) = N3.frac (7491914639503) 1099511627776 := root129_rdn_cert (7491914639503 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7491914639844 : Int)-1) * 11184184903966938186329085706240000 < (76207432918404231927749244134976911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3981991035486077661555572065959935 rfl
  have hInt84 : (76207432918404231927749244134976911 : Int) * 1099511627776 ≤ (7491914639844 : Int) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7202193868480860524773513640280064 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.hi))) = N3.frac (7491914639844) 1099511627776 := root129_rup_cert (7491914639844 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082F04.g.lo = N3.frac (7491914639503) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7491914639503 : Int) * 1099511627776 = (7491914639503 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.lo))) = q11EdgeS003G018082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082F04.g.hi = N3.frac (1872978659961) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7491914639844 : Int) * 274877906944 = (1872978659961 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F04AtanValue.hi))) = q11EdgeS003G018082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082F04.l.lo = N3.frac (132428977977) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (132428977977 : Int) * 68719476736 = (132428977977 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.lo) = q11EdgeS003G018082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082F04.l.hi = N3.frac (4237727295363) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4237727295363 : Int) * 2199023255552 = (4237727295363 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F04LogValue.hi) = q11EdgeS003G018082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082F04.a.lo = N3.frac (419960741965) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (419960741965 : Int) * 274877906944 = (419960741965 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G018082F04AtanValue.lo = q11EdgeS003G018082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082F04.a.hi = N3.frac (839921483931) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (839921483931 : Int) * 549755813888 = (839921483931 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G018082F04AtanValue.hi = q11EdgeS003G018082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082F04_exact : edge (q11EdgeS003G018082X + frequencyEdge 4) q11EdgeS003G018082Y = q11EdgeS003G018082F04 := by
  rw [q11EdgeS003G018082F04U_exact]
  exact q11EdgeS003G018082F04AtU_exact

end Li2Lean.P0.Q11Data
end
