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
def q11EdgeS003G018082F00U : Rat := ((14562075264224791216101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082F00LogArgument : Rat := ((214308434130181765569170732342164166481642201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082F00AtanArgument : Rat := ((4854025088074930405367 : Rat) / 500488442450000000000)
theorem q11EdgeS003G018082F00U_exact : q11EdgeS003G018082X + frequencyEdge 0 = q11EdgeS003G018082F00U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 2 + (1 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (14562075264224791216101 : Int) * 5085978456903348245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G018082X + frequencyEdge 0) = N3.frac (14562075264224791216101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082F00U = N3.frac (14562075264224791216101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14562075264224791216101 : Int) * 5085978456903348245000 = (14562075264224791216101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X + frequencyEdge 0) = q11EdgeS003G018082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082F00LogArgument_exact : q11EdgeS003G018082F00U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082F00LogArgument := by
  have hBridge1 : q11EdgeS003G018082F00U = N3.frac (14562075264224791216101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14562075264224791216101 : Int) * (14562075264224791216101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (212054036000947522911148232342164166481642201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082F00U * q11EdgeS003G018082F00U) = N3.frac (212054036000947522911148232342164166481642201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00U ^ 2) = (q11EdgeS003G018082F00U * q11EdgeS003G018082F00U) := pow_two q11EdgeS003G018082F00U
  have hBridge8 : (q11EdgeS003G018082F00U ^ 2) = N3.frac (212054036000947522911148232342164166481642201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((212054036000947522911148232342164166481642201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082F00U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082F00LogArgument = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 = (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082F00U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082F00AtanArgument_exact : q11EdgeS003G018082F00U / q11EdgeS003G018082Y = q11EdgeS003G018082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G018082F00U = N3.frac (14562075264224791216101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14562075264224791216101 : Int) * 1017195691380669649 * (500488442450000000000 : Int) = (4854025088074930405367 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082F00U / q11EdgeS003G018082Y) = N3.frac (4854025088074930405367) (500488442450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082F00AtanArgument = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hInt10 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4854025088074930405367 : Int) * 500488442450000000000 = (4854025088074930405367 : Int) * 500488442450000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082F00U / q11EdgeS003G018082Y) = q11EdgeS003G018082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082F00LogK : Int := 3
def q11EdgeS003G018082F00LogDown : Rat := ((1138675745785 : Rat) / 1099511627776)
def q11EdgeS003G018082F00LogUp : Rat := ((569337872893 : Rat) / 549755813888)
def q11EdgeS003G018082F00LogY : Rat := ((39164118009 : Rat) / 2238187373561)
theorem q11EdgeS003G018082F00LogK_exact : logRed q11EdgeS003G018082F00LogArgument = q11EdgeS003G018082F00LogK := by
  have hBridge1 : q11EdgeS003G018082F00LogArgument = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8257942966128153315143413759324719058802199 : Int) * 214308434130181765569170732342164166481642201 + (68416697945281434595641579553884439106672542 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082F00LogArgument.num = (214308434130181765569170732342164166481642201 : Int) ∧ q11EdgeS003G018082F00LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-8257942966128153315143413759324719058802199) (68416697945281434595641579553884439106672542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214308434130181765569170732342164166481642201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214308434130181765569170732342164166481642201 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214308434130181765569170732342164166481642201 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (206937414912679706891894859933956640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214308434130181765569170732342164166481642201 : Int) * 1 * (206937414912679706891894859933956640200000000 : Int) = (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082F00LogArgument / pow2z (3 : Int)) = N3.frac (214308434130181765569170732342164166481642201) (206937414912679706891894859933956640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (206937414912679706891894859933956640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206937414912679706891894859933956640199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214308434130181765569170732342164166481642201 : Int) * 3 ≤ (4 : Int) * 206937414912679706891894859933956640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184824357260173530860067242709334061355073397 rfl
  have hBridge42 : (q11EdgeS003G018082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (206937414912679706891894859933956640200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206937414912679706891894859933956640199999999 rfl
  have hInt45 : (2 : Int) * 206937414912679706891894859933956640200000000 ≤ (214308434130181765569170732342164166481642201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229050472565185882923722477158579219044926603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G018082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214308434130181765569170732342164166481642201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G018082F00LogDown_exact : rdn (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK) = q11EdgeS003G018082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogArgument = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206937414912679706891894859933956640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214308434130181765569170732342164166481642201 : Int) * 1 * (206937414912679706891894859933956640200000000 : Int) = (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK) = N3.frac (214308434130181765569170732342164166481642201) (206937414912679706891894859933956640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206937414912679706891894859933956640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1138675745785 : Int) * 206937414912679706891894859933956640200000000 ≤ (214308434130181765569170732342164166481642201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86281853748959032884738561260763686125374976 rfl
  have hInt18 : (214308434130181765569170732342164166481642201 : Int) * 1099511627776 < ((1138675745785 : Int)+1) * 206937414912679706891894859933956640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120655561163720674007156298673192954074625023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK)) = N3.frac (1138675745785) 1099511627776 := root129_rdn_cert (1138675745785 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F00LogDown = N3.frac (1138675745785) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1138675745785 : Int) * 1099511627776 = (1138675745785 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK)) = q11EdgeS003G018082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F00LogUp_exact : rup (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK) = q11EdgeS003G018082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G018082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogArgument = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206937414912679706891894859933956640200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214308434130181765569170732342164166481642201 : Int) * 1 * (206937414912679706891894859933956640200000000 : Int) = (214308434130181765569170732342164166481642201 : Int) * 25867176864084963361486857491744580025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK) = N3.frac (214308434130181765569170732342164166481642201) (206937414912679706891894859933956640200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206937414912679706891894859933956640200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1138675745786 : Int)-1) * 206937414912679706891894859933956640200000000 < (214308434130181765569170732342164166481642201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86281853748959032884738561260763686125374975 rfl
  have hInt18 : (214308434130181765569170732342164166481642201 : Int) * 1099511627776 ≤ (1138675745786 : Int) * 206937414912679706891894859933956640200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120655561163720674007156298673192954074625024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK)) = N3.frac (1138675745786) 1099511627776 := root129_rup_cert (1138675745786 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F00LogUp = N3.frac (569337872893) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1138675745786 : Int) * 549755813888 = (569337872893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082F00LogArgument / pow2z q11EdgeS003G018082F00LogK)) = q11EdgeS003G018082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F00LogY_exact : logCoordinate q11EdgeS003G018082F00LogDown = q11EdgeS003G018082F00LogY := by
  have hBridge1 : q11EdgeS003G018082F00LogDown = N3.frac (1138675745785) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1138675745785 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (39164118009 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082F00LogDown - (1 : Rat)) = N3.frac (39164118009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1138675745785 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2238187373561 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082F00LogDown + (1 : Rat)) = N3.frac (2238187373561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39164118009 : Int) * 1099511627776 * (2238187373561 : Int) = (39164118009 : Int) * 1099511627776 * (2238187373561 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082F00LogDown - (1 : Rat)) / (q11EdgeS003G018082F00LogDown + (1 : Rat))) = N3.frac (39164118009) (2238187373561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082F00LogDown = ((q11EdgeS003G018082F00LogDown - (1 : Rat)) / (q11EdgeS003G018082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082F00LogDown = N3.frac (39164118009) (2238187373561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt23 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39164118009 : Int) * 2238187373561 = (39164118009 : Int) * 2238187373561 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082F00LogDown = q11EdgeS003G018082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082F00LogH0 : Rat := ((1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852 : Rat) / 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385)
def q11EdgeS003G018082F00LogH1 : Rat := ((242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721 : Rat) / 727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555)
def q11EdgeS003G018082F00LogH2 : Rat := ((9681984153953056251337950971270180580397724857783882530354318467586250144352 : Rat) / 48399333143599333215029557789311026787904612150037241661238543484336866163985)
def q11EdgeS003G018082F00LogH3 : Rat := ((276109842917128053806547087644265404666359890991831 : Rat) / 1932308617750410179017198277547493815921187161907757)
def q11EdgeS003G018082F00LogH4 : Rat := ((55118114364101566883144660 : Rat) / 495938789197620848820251379)
def q11EdgeS003G018082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F00LogP1 : Rat := ((1533828139422878124081 : Rat) / 5009482719167887361820721)
def q11EdgeS003G018082F00LogP2 : Rat := ((2352628761285448053344768538344265632094561 : Rat) / 25094917113641690636586990617499919687288144959841)
def q11EdgeS003G018082F00LogP3 : Rat := ((3608528195675209272674376083516344032827430538915686662483223441 : Rat) / 125712553619738527831245604647561108540011979610486341977242970089186665361)
def q11EdgeS003G018082F00LogP4 : Rat := ((5534862088427501721222210015551619116109936042362296860119760172885103628864045782721 : Rat) / 629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281)
def q11EdgeS003G018082F00LogP5 : Rat := ((8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401 : Rat) / 3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601)
def q11EdgeS003G018082F00LogP6 : Rat := ((13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481 : Rat) / 15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321)
theorem q11EdgeS003G018082F00LogH6_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 6 0 = q11EdgeS003G018082F00LogH6 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082F00LogH5_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 5 1 = q11EdgeS003G018082F00LogH5 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5009482719167887361820721 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH6)) = q11EdgeS003G018082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 5 0 q11EdgeS003G018082F00LogH6 q11EdgeS003G018082F00LogH5 q11EdgeS003G018082F00LogH6_exact hBridge32
theorem q11EdgeS003G018082F00LogH4_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 4 2 = q11EdgeS003G018082F00LogH4 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH4 = N3.frac (55118114364101566883144660) (495938789197620848820251379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55104309910846760980027931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (1 : Int) * (55104309910846760980027931 : Int) = (1533828139422878124081 : Int) * 5009482719167887361820721 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH5) = N3.frac (1533828139422878124081) (55104309910846760980027931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55104309910846760980027931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (495938789197620848820251379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55104309910846760980027931 + (1533828139422878124081 : Int) * 9) * (495938789197620848820251379 : Int) = (55118114364101566883144660 : Int) * 9 * 55104309910846760980027931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH5)) = N3.frac (55118114364101566883144660) (495938789197620848820251379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495938789197620848820251379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495938789197620848820251379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55118114364101566883144660 : Int) * 495938789197620848820251379 = (55118114364101566883144660 : Int) * 495938789197620848820251379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH5)) = q11EdgeS003G018082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 4 1 q11EdgeS003G018082F00LogH5 q11EdgeS003G018082F00LogH4 q11EdgeS003G018082F00LogH5_exact hBridge32
theorem q11EdgeS003G018082F00LogH3_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 3 3 = q11EdgeS003G018082F00LogH3 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH3 = N3.frac (276109842917128053806547087644265404666359890991831) (1932308617750410179017198277547493815921187161907757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH4 = N3.frac (55118114364101566883144660) (495938789197620848820251379) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495938789197620848820251379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276044088250058597002456896792499116560169594558251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (55118114364101566883144660 : Int) * (276044088250058597002456896792499116560169594558251 : Int) = (9393523867065257727170121680898300884328061940 : Int) * 5009482719167887361820721 * 495938789197620848820251379 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH4) = N3.frac (9393523867065257727170121680898300884328061940) (276044088250058597002456896792499116560169594558251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (276044088250058597002456896792499116560169594558251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1932308617750410179017198277547493815921187161907757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 276044088250058597002456896792499116560169594558251 + (9393523867065257727170121680898300884328061940 : Int) * 7) * (1932308617750410179017198277547493815921187161907757 : Int) = (276109842917128053806547087644265404666359890991831 : Int) * 7 * 276044088250058597002456896792499116560169594558251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH4)) = N3.frac (276109842917128053806547087644265404666359890991831) (1932308617750410179017198277547493815921187161907757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1932308617750410179017198277547493815921187161907757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1932308617750410179017198277547493815921187161907757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (276109842917128053806547087644265404666359890991831 : Int) * 1932308617750410179017198277547493815921187161907757 = (276109842917128053806547087644265404666359890991831 : Int) * 1932308617750410179017198277547493815921187161907757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH4)) = q11EdgeS003G018082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 3 2 q11EdgeS003G018082F00LogH4 q11EdgeS003G018082F00LogH3 q11EdgeS003G018082F00LogH4_exact hBridge32
theorem q11EdgeS003G018082F00LogH2_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 2 4 = q11EdgeS003G018082F00LogH2 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH2 = N3.frac (9681984153953056251337950971270180580397724857783882530354318467586250144352) (48399333143599333215029557789311026787904612150037241661238543484336866163985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH3 = N3.frac (276109842917128053806547087644265404666359890991831) (1932308617750410179017198277547493815921187161907757) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1932308617750410179017198277547493815921187161907757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9679866628719866643005911557862205357580922430007448332247708696867373232797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (276109842917128053806547087644265404666359890991831 : Int) * (9679866628719866643005911557862205357580922430007448332247708696867373232797 : Int) = (423505046637921666407882681595044563360485555286839621321954143775382311 : Int) * 5009482719167887361820721 * 1932308617750410179017198277547493815921187161907757 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH3) = N3.frac (423505046637921666407882681595044563360485555286839621321954143775382311) (9679866628719866643005911557862205357580922430007448332247708696867373232797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9679866628719866643005911557862205357580922430007448332247708696867373232797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48399333143599333215029557789311026787904612150037241661238543484336866163985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9679866628719866643005911557862205357580922430007448332247708696867373232797 + (423505046637921666407882681595044563360485555286839621321954143775382311 : Int) * 5) * (48399333143599333215029557789311026787904612150037241661238543484336866163985 : Int) = (9681984153953056251337950971270180580397724857783882530354318467586250144352 : Int) * 5 * 9679866628719866643005911557862205357580922430007448332247708696867373232797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH3)) = N3.frac (9681984153953056251337950971270180580397724857783882530354318467586250144352) (48399333143599333215029557789311026787904612150037241661238543484336866163985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48399333143599333215029557789311026787904612150037241661238543484336866163985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48399333143599333215029557789311026787904612150037241661238543484336866163985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9681984153953056251337950971270180580397724857783882530354318467586250144352 : Int) * 48399333143599333215029557789311026787904612150037241661238543484336866163985 = (9681984153953056251337950971270180580397724857783882530354318467586250144352 : Int) * 48399333143599333215029557789311026787904612150037241661238543484336866163985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH3)) = q11EdgeS003G018082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 2 3 q11EdgeS003G018082F00LogH3 q11EdgeS003G018082F00LogH2 q11EdgeS003G018082F00LogH3_exact hBridge32
theorem q11EdgeS003G018082F00LogH1_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 1 5 = q11EdgeS003G018082F00LogH1 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH1 = N3.frac (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721) (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH2 = N3.frac (9681984153953056251337950971270180580397724857783882530354318467586250144352) (48399333143599333215029557789311026787904612150037241661238543484336866163985) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48399333143599333215029557789311026787904612150037241661238543484336866163985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (9681984153953056251337950971270180580397724857783882530354318467586250144352 : Int) * (242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185 : Int) = (14850499740779605059757641926439046298918468088101397894468006061104251614730037586040789217340512 : Int) * 5009482719167887361820721 * 48399333143599333215029557789311026787904612150037241661238543484336866163985 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH2) = N3.frac (14850499740779605059757641926439046298918468088101397894468006061104251614730037586040789217340512) (242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185 + (14850499740779605059757641926439046298918468088101397894468006061104251614730037586040789217340512 : Int) * 3) * (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 : Int) = (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721 : Int) * 3 * 242455623002110441555974356011544377959970928780031744578395485464130888293621097617505072028556933185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH2)) = N3.frac (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721) (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721 : Int) * 727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 = (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721 : Int) * 727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH2)) = q11EdgeS003G018082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 1 4 q11EdgeS003G018082F00LogH2 q11EdgeS003G018082F00LogH1 q11EdgeS003G018082F00LogH2_exact hBridge32
theorem q11EdgeS003G018082F00LogH0_exact : hsum (q11EdgeS003G018082F00LogY ^ 2) 0 6 = q11EdgeS003G018082F00LogH0 := by
  have hBridge1 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt2 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge6 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge8 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F00LogH0 = N3.frac (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852) (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F00LogH1 = N3.frac (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721) (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555) := rfl
  have hInt19 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1533828139422878124081 : Int) * (242500174501332780371153628937323695098867684184296048772078889482314201048465287730263194396208954721 : Int) * (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) = (123984530488367510139607018584565725474990214249239640542739621333373956240754037217136804560117338551171389483170116245467 : Int) * 5009482719167887361820721 * 727366869006331324667923068034633133879912786340095233735186456392392664880863292852515216085670799555 := rfl
  have hBridge23 : ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH1) = N3.frac (123984530488367510139607018584565725474990214249239640542739621333373956240754037217136804560117338551171389483170116245467) (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 + (123984530488367510139607018584565725474990214249239640542739621333373956240754037217136804560117338551171389483170116245467 : Int) * 1) * (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) = (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852 : Int) * 1 * 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH1)) = N3.frac (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852) (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852 : Int) * 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 = (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852 : Int) * 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F00LogY ^ 2) * q11EdgeS003G018082F00LogH1)) = q11EdgeS003G018082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 0 5 q11EdgeS003G018082F00LogH1 q11EdgeS003G018082F00LogH0 q11EdgeS003G018082F00LogH1_exact hBridge32
theorem q11EdgeS003G018082F00LogP0_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F00LogP0 := by
  have hBridge1 : q11EdgeS003G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082F00LogP1_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F00LogP1 := by
  have hBridge1 : q11EdgeS003G018082F00LogP1 = N3.frac (1533828139422878124081) (5009482719167887361820721) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1533828139422878124081 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 1 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP0 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1533828139422878124081 : Int) * 5009482719167887361820721 = (1533828139422878124081 : Int) * 5009482719167887361820721 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP0 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 0 q11EdgeS003G018082F00LogP0 q11EdgeS003G018082F00LogP1 q11EdgeS003G018082F00LogP0_exact hBridge19
theorem q11EdgeS003G018082F00LogP2_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F00LogP2 := by
  have hBridge1 : q11EdgeS003G018082F00LogP2 = N3.frac (2352628761285448053344768538344265632094561) (25094917113641690636586990617499919687288144959841) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP1 = N3.frac (1533828139422878124081) (5009482719167887361820721) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25094917113641690636586990617499919687288144959841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1533828139422878124081 : Int) * (1533828139422878124081 : Int) * (25094917113641690636586990617499919687288144959841 : Int) = (2352628761285448053344768538344265632094561 : Int) * 5009482719167887361820721 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP1 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (2352628761285448053344768538344265632094561) (25094917113641690636586990617499919687288144959841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25094917113641690636586990617499919687288144959841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25094917113641690636586990617499919687288144959841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2352628761285448053344768538344265632094561 : Int) * 25094917113641690636586990617499919687288144959841 = (2352628761285448053344768538344265632094561 : Int) * 25094917113641690636586990617499919687288144959841 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP1 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 1 q11EdgeS003G018082F00LogP1 q11EdgeS003G018082F00LogP2 q11EdgeS003G018082F00LogP1_exact hBridge19
theorem q11EdgeS003G018082F00LogP3_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F00LogP3 := by
  have hBridge1 : q11EdgeS003G018082F00LogP3 = N3.frac (3608528195675209272674376083516344032827430538915686662483223441) (125712553619738527831245604647561108540011979610486341977242970089186665361) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP2 = N3.frac (2352628761285448053344768538344265632094561) (25094917113641690636586990617499919687288144959841) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (25094917113641690636586990617499919687288144959841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125712553619738527831245604647561108540011979610486341977242970089186665361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2352628761285448053344768538344265632094561 : Int) * (1533828139422878124081 : Int) * (125712553619738527831245604647561108540011979610486341977242970089186665361 : Int) = (3608528195675209272674376083516344032827430538915686662483223441 : Int) * 25094917113641690636586990617499919687288144959841 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP2 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (3608528195675209272674376083516344032827430538915686662483223441) (125712553619738527831245604647561108540011979610486341977242970089186665361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125712553619738527831245604647561108540011979610486341977242970089186665361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125712553619738527831245604647561108540011979610486341977242970089186665361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3608528195675209272674376083516344032827430538915686662483223441 : Int) * 125712553619738527831245604647561108540011979610486341977242970089186665361 = (3608528195675209272674376083516344032827430538915686662483223441 : Int) * 125712553619738527831245604647561108540011979610486341977242970089186665361 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP2 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 2 q11EdgeS003G018082F00LogP2 q11EdgeS003G018082F00LogP3 q11EdgeS003G018082F00LogP2_exact hBridge19
theorem q11EdgeS003G018082F00LogP4_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F00LogP4 := by
  have hBridge1 : q11EdgeS003G018082F00LogP4 = N3.frac (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721) (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP3 = N3.frac (3608528195675209272674376083516344032827430538915686662483223441) (125712553619738527831245604647561108540011979610486341977242970089186665361) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (125712553619738527831245604647561108540011979610486341977242970089186665361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3608528195675209272674376083516344032827430538915686662483223441 : Int) * (1533828139422878124081 : Int) * (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 : Int) = (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721 : Int) * 125712553619738527831245604647561108540011979610486341977242970089186665361 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP3 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721) (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721 : Int) * 629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 = (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721 : Int) * 629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP3 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 3 q11EdgeS003G018082F00LogP3 q11EdgeS003G018082F00LogP4 q11EdgeS003G018082F00LogP3_exact hBridge19
theorem q11EdgeS003G018082F00LogP5_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F00LogP5 := by
  have hBridge1 : q11EdgeS003G018082F00LogP5 = N3.frac (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401) (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP4 = N3.frac (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721) (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5534862088427501721222210015551619116109936042362296860119760172885103628864045782721 : Int) * (1533828139422878124081 : Int) * (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 : Int) = (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401 : Int) * 629754864940546601444089236393621760934989425402679856047780481725015294269145708097415771502745281 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP4 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401) (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401 : Int) * 3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 = (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401 : Int) * 3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP4 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 4 q11EdgeS003G018082F00LogP4 q11EdgeS003G018082F00LogP5 q11EdgeS003G018082F00LogP4_exact hBridge19
theorem q11EdgeS003G018082F00LogP6_exact : (q11EdgeS003G018082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F00LogP6 := by
  have hBridge1 : q11EdgeS003G018082F00LogP6 = N3.frac (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481) (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321) := rfl
  have hBridge2 : q11EdgeS003G018082F00LogP5 = N3.frac (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401) (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601) := rfl
  have hBridge3 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hInt4 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge8 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge10 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge9.trans hBridge8
  have hInt11 : (3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8489527219054980498482827060660547805229206647508376036482092507072557402791954891045063111804155803804401 : Int) * (1533828139422878124081 : Int) * (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 : Int) = (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481 : Int) * 3154746113231575045216978307730591371456603485860222267610851701072593995771497149788344249885874145721093117885798050767601 * 5009482719167887361820721 := rfl
  have hBridge15 : (q11EdgeS003G018082F00LogP5 * (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481) (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481 : Int) * 15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 = (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481 : Int) * 15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 := rfl
  have hBridge19 : (q11EdgeS003G018082F00LogP5 * (q11EdgeS003G018082F00LogY ^ 2)) = q11EdgeS003G018082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00LogY ^ 2) 5 q11EdgeS003G018082F00LogP5 q11EdgeS003G018082F00LogP6 q11EdgeS003G018082F00LogP5_exact hBridge19
def q11EdgeS003G018082F00LogPositive : QI := ⟨((581213225261 : Rat) / 274877906944), ((1162426450523 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082F00LogPositive_exact : logPos q11EdgeS003G018082F00LogArgument q11EdgeS003G018082F00LogK = q11EdgeS003G018082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082F00LogArgument q11EdgeS003G018082F00LogK q11EdgeS003G018082F00LogDown q11EdgeS003G018082F00LogUp q11EdgeS003G018082F00LogY q11EdgeS003G018082F00LogH0 q11EdgeS003G018082F00LogP6 q11EdgeS003G018082F00LogPositive
    q11EdgeS003G018082F00LogDown_exact q11EdgeS003G018082F00LogUp_exact q11EdgeS003G018082F00LogY_exact q11EdgeS003G018082F00LogH0_exact q11EdgeS003G018082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00LogDown = N3.frac (1138675745785) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082F00LogUp = N3.frac (569337872893) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082F00LogY = N3.frac (39164118009) (2238187373561) := rfl
  have hBridge7 : q11EdgeS003G018082F00LogH0 = N3.frac (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852) (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385) := rfl
  have hBridge8 : q11EdgeS003G018082F00LogP6 = N3.frac (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481) (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1138675745785 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1138675745784 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2238187373561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2238187373560 rfl
  have hInt15 : (0 : Int) * 2238187373561 ≤ (39164118009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39164118009 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39164118009 : Int) * (1214701238124644759918676255494862243736267332270434812670720644534282062328267156705729673010621663441172021775515419661771852 : Int) * (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) = (47572702635591997228658510113267019606885694874210922905177911781613163535116148221702092600240969137461942090085403602432791677762482668 : Int) * 2238187373561 * 1214577253594156392408536648476277678010792342056185573030177904912948688372026402668512536206061546102620850386032249545526385 := rfl
  have hBridge21 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0) = N3.frac (47572702635591997228658510113267019606885694874210922905177911781613163535116148221702092600240969137461942090085403602432791677762482668) (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (47572702635591997228658510113267019606885694874210922905177911781613163535116148221702092600240969137461942090085403602432791677762482668 : Int) * (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) = (95145405271183994457317020226534039213771389748421845810355823563226327070232296443404185200481938274923884180170807204865583355524965336 : Int) * 1 * 2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) = N3.frac (95145405271183994457317020226534039213771389748421845810355823563226327070232296443404185200481938274923884180170807204865583355524965336) (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35371521241392615058510538947671058373848121268622844110167872985850108442739465705842761265703177697933862461912582844438597248335137572179039399098669589773081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39164118009 : Int) * (13021475738982981421397765864710264324820924149195350072279761127991226357035406874151448314160026263371347279612392777931880481 : Int) * (35371521241392615058510538947671058373848121268622844110167872985850108442739465705842761265703177697933862461912582844438597248335137572179039399098669589773081 : Int) = (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 2238187373561 * 15803646137595634436330719138986727246127023558874122865333263614296222533071758538952987259726869992143007410452563431191651693513785618214997260321 := rfl
  have hBridge31 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) = N3.frac (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329) (35371521241392615058510538947671058373848121268622844110167872985850108442739465705842761265703177697933862461912582844438597248335137572179039399098669589773081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2238187373561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (39164118009 : Int) * (39164118009 : Int) * (5009482719167887361820721 : Int) = (1533828139422878124081 : Int) * 2238187373561 * 2238187373561 := rfl
  have hBridge36 : (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) = N3.frac (1533828139422878124081) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082F00LogY ^ 2) = (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogY) := pow_two q11EdgeS003G018082F00LogY
  have hBridge38 : (q11EdgeS003G018082F00LogY ^ 2) = N3.frac (1533828139422878124081) (5009482719167887361820721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5009482719167887361820721 - (1533828139422878124081 : Int) * 1) * (5009482719167887361820721 : Int) = (5007948891028464483696640 : Int) * 1 * 5009482719167887361820721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2)) = N3.frac (5007948891028464483696640) (5009482719167887361820721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (35371521241392615058510538947671058373848121268622844110167872985850108442739465705842761265703177697933862461912582844438597248335137572179039399098669589773081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5009482719167887361820721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35360691014469853257713515831869339343876955569253985727121728128525363110549821442974918209910131789723080463780607783141430329729387850071949692063156577239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5007948891028464483696640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 5009482719167887361820721 * (35360691014469853257713515831869339343876955569253985727121728128525363110549821442974918209910131789723080463780607783141430329729387850071949692063156577239040 : Int) = (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 35371521241392615058510538947671058373848121268622844110167872985850108442739465705842761265703177697933862461912582844438597248335137572179039399098669589773081 * (5007948891028464483696640 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))) = N3.frac (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329) (35360691014469853257713515831869339343876955569253985727121728128525363110549821442974918209910131789723080463780607783141430329729387850071949692063156577239040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (35360691014469853257713515831869339343876955569253985727121728128525363110549821442974918209910131789723080463780607783141430329729387850071949692063156577239040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * (17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 : Int) = (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 1 * 35360691014469853257713515831869339343876955569253985727121728128525363110549821442974918209910131789723080463780607783141430329729387850071949692063156577239040 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2)))) = N3.frac (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329) (17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G018082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G018082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G018082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((569337872893 : Int) * 1099511627776 - (1138675745785 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1138675745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1138675745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1138675745785 : Int) = (1 : Int) * 1099511627776 * (1138675745785 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) / q11EdgeS003G018082F00LogDown) = N3.frac (1) (1138675745785) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((95145405271183994457317020226534039213771389748421845810355823563226327070232296443404185200481938274923884180170807204865583355524965336 : Int) * 17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 - (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985) * (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) = (47648332681427970413623006015549622072710779346863041605853610236658696831074472416700947494441705563703442039859039476136212815895566705282961240312177402427771 : Int) * 2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 * 17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) = N3.frac (47648332681427970413623006015549622072710779346863041605853610236658696831074472416700947494441705563703442039859039476136212815895566705282961240312177402427771) (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((47648332681427970413623006015549622072710779346863041605853610236658696831074472416700947494441705563703442039859039476136212815895566705282961240312177402427771 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) * (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Int) = (274522036690156767550220679457473953509106465596022582093698145360333375207733818842326732237249373262994757126217028494207785602194244096044540870715264106606798657956724298379 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogK : Rat) * L2.lo)) = N3.frac (274522036690156767550220679457473953509106465596022582093698145360333375207733818842326732237249373262994757126217028494207785602194244096044540870715264106606798657956724298379) (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((95145405271183994457317020226534039213771389748421845810355823563226327070232296443404185200481938274923884180170807204865583355524965336 : Int) * 17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 + (509974612492859966030276660054464720610869381171524612624831244478979342163565842210597133514027374289214759048060870533783498121167682329 : Int) * 2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985) * (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) = (47648332681427970413701542105873522507479441952511429172827684121359111621418696428350710313134894703403873998420199691776751888788968079345163899022837225506437 : Int) * 2718451473208837543342341520168533448760706955079305909994433641189686223167345635051985075125647811359343876904109853570146235540376906985 * 17680345507234926628856757915934669671938477784626992863560864064262681555274910721487459104955065894861540231890303891570715164864693925035974846031578288619520 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) = N3.frac (47648332681427970413701542105873522507479441952511429172827684121359111621418696428350710313134894703403873998420199691776751888788968079345163899022837225506437) (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1138675745785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((47648332681427970413701542105873522507479441952511429172827684121359111621418696428350710313134894703403873998420199691776751888788968079345163899022837225506437 : Int) * 1138675745785 + (1 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) * (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) = (47648332682623558015436707794381154058064967770952064370462792982267206293388171076517674233792981324336457467537881279521622447414261076320107305411492223272581 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 * 1138675745785 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) / q11EdgeS003G018082F00LogDown)) = N3.frac (47648332682623558015436707794381154058064967770952064370462792982267206293388171076517674233792981324336457467537881279521622447414261076320107305411492223272581) (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((47648332682623558015436707794381154058064967770952064370462792982267206293388171076517674233792981324336457467537881279521622447414261076320107305411492223272581 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040) * (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Int) = (274522036690270787669496522275829780844141799182016342341770480709784187052921602871206031990306832153651859566185467789509072816958396105053900351399836242296354797848662945141 : Int) * 1361386604057089350421970359526969564739262789416278450494186532948226479756168125554534351081540073904338597855553399650945067694581432227770063144431528223703040 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) / q11EdgeS003G018082F00LogDown)) + ((q11EdgeS003G018082F00LogK : Rat) * L2.hi)) = N3.frac (274522036690270787669496522275829780844141799182016342341770480709784187052921602871206031990306832153651859566185467789509072816958396105053900351399836242296354797848662945141) (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2324852901044 : Int) * 129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 ≤ (274522036690156767550220679457473953509106465596022582093698145360333375207733818842326732237249373262994757126217028494207785602194244096044540870715264106606798657956724298379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90822790372824722016939513951861147332188964341360649073202975308232787322266610837542082196640735971274894138824239544011158275544927515339586008886290222290187475545808175104 rfl
  have hInt114 : (274522036690156767550220679457473953509106465596022582093698145360333375207733818842326732237249373262994757126217028494207785602194244096044540870715264106606798657956724298379 : Int) * 1099511627776 < ((2324852901044 : Int)+1) * 129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39009153526052359894335430308447076844147590130254040800891657121674675728210238294474514700631381062143627537768911515229666203995080288364681792821123281709812524454191824895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogK : Rat) * L2.lo))) = N3.frac (2324852901044) 1099511627776 := root129_rdn_cert (2324852901044 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2324852901046 : Int)-1) * 129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 < (274522036690270787669496522275829780844141799182016342341770480709784187052921602871206031990306832153651859566185467789509072816958396105053900351399836242296354797848662945141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86357293418143251670399774811448668767015014806840965467516262425447854255204026220766943023962520963136384105191742338200409154186379538267257929295492293810817717155099836415 rfl
  have hInt118 : (274522036690270787669496522275829780844141799182016342341770480709784187052921602871206031990306832153651859566185467789509072816958396105053900351399836242296354797848662945141 : Int) * 1099511627776 ≤ (2324852901046 : Int) * 129831943898877081911274944260308224176336554471614689874094632429907463050476849132016596897272117033418521676593151059240824479540007803704267801707413504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43474650480733830240875169448859555409321539664773724406578370004459608795272822911249653873309596070282137571401408721040415325353628265437009872411921210189182282844900163584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) / q11EdgeS003G018082F00LogDown)) + ((q11EdgeS003G018082F00LogK : Rat) * L2.hi))) = N3.frac (2324852901046) 1099511627776 := root129_rup_cert (2324852901046 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082F00LogPositive.lo = N3.frac (581213225261) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G018082F00LogPositive.hi = N3.frac (1162426450523) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2324852901044 : Int) * 274877906944 = (581213225261 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogK : Rat) * L2.lo))) = q11EdgeS003G018082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2324852901046 : Int) * 549755813888 = (1162426450523 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F00LogY * q11EdgeS003G018082F00LogP6) / ((1 : Rat) - (q11EdgeS003G018082F00LogY ^ 2))))) + ((q11EdgeS003G018082F00LogUp - q11EdgeS003G018082F00LogDown) / q11EdgeS003G018082F00LogDown)) + ((q11EdgeS003G018082F00LogK : Rat) * L2.hi))) = q11EdgeS003G018082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082F00LogValue : QI := ⟨((581213225261 : Rat) / 274877906944), ((1162426450523 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082F00LogValue_exact : logI q11EdgeS003G018082F00LogArgument = q11EdgeS003G018082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082F00LogArgument q11EdgeS003G018082F00LogK q11EdgeS003G018082F00LogPositive q11EdgeS003G018082F00LogValue q11EdgeS003G018082F00LogK_exact q11EdgeS003G018082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00LogArgument = N3.frac (214308434130181765569170732342164166481642201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (214308434130181765569170732342164166481642201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214308434130181765569170732342164166481642200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F00LogPositive.lo = N3.frac (581213225261) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G018082F00LogPositive.hi = N3.frac (1162426450523) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G018082F00LogValue.lo = N3.frac (581213225261) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G018082F00LogValue.hi = N3.frac (1162426450523) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (581213225261 : Int) * 274877906944 = (581213225261 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G018082F00LogPositive.lo = q11EdgeS003G018082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1162426450523 : Int) * 549755813888 = (1162426450523 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G018082F00LogPositive.hi = q11EdgeS003G018082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082F00AtanMagnitude : Rat := ((4854025088074930405367 : Rat) / 500488442450000000000)
def q11EdgeS003G018082F00AtanReduced : Rat := ((500488442450000000000 : Rat) / 4854025088074930405367)
def q11EdgeS003G018082F00AtanRatio : Rat := ((500488442450000000000 : Rat) / 4854025088074930405367)
def q11EdgeS003G018082F00AtanDown : Rat := ((113368359671 : Rat) / 1099511627776)
def q11EdgeS003G018082F00AtanUp : Rat := ((14171044959 : Rat) / 137438953472)
def q11EdgeS003G018082F00AtanIndex : Nat := 0
theorem q11EdgeS003G018082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082F00AtanArgument = q11EdgeS003G018082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082F00AtanArgument = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (0 : Int) * 500488442450000000000 ≤ (4854025088074930405367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4854025088074930405367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082F00AtanMagnitude = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4854025088074930405367 : Int) * 500488442450000000000 = (4854025088074930405367 : Int) * 500488442450000000000 := rfl
  have hBridge11 : q11EdgeS003G018082F00AtanArgument = q11EdgeS003G018082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082F00AtanMagnitude = q11EdgeS003G018082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G018082F00AtanMagnitude = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (1 : Int) * 500488442450000000000 < (4854025088074930405367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4353536645624930405366 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 500488442450000000000 * (4854025088074930405367 : Int) = (500488442450000000000 : Int) * 1 * (4854025088074930405367 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082F00AtanMagnitude) = N3.frac (500488442450000000000) (4854025088074930405367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082F00AtanReduced = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hInt14 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500488442450000000000 : Int) * 4854025088074930405367 = (500488442450000000000 : Int) * 4854025088074930405367 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082F00AtanMagnitude) = q11EdgeS003G018082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082F00AtanIndex_exact : atIdx q11EdgeS003G018082F00AtanReduced = q11EdgeS003G018082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G018082F00AtanReduced = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4854025088074930405367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4854025088074930405366 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (500488442450000000000 : Int) * 8 < (1 : Int) * 4854025088074930405367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 850117548474930405366 rfl
  have hBridge13 : q11EdgeS003G018082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082F00AtanIndex]
theorem q11EdgeS003G018082F00AtanRatio_exact : (q11EdgeS003G018082F00AtanReduced - (q11EdgeS003G018082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082F00AtanReduced * ((q11EdgeS003G018082F00AtanIndex : Rat) / 4)) = q11EdgeS003G018082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G018082F00AtanReduced = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((500488442450000000000 : Int) * 1 - (0 : Int) * 4854025088074930405367) * (4854025088074930405367 : Int) = (500488442450000000000 : Int) * 4854025088074930405367 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082F00AtanReduced - ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (500488442450000000000) (4854025088074930405367) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500488442450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4854025088074930405367 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082F00AtanReduced * ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082F00AtanReduced * ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (500488442450000000000 : Int) * 1 * (4854025088074930405367 : Int) = (500488442450000000000 : Int) * 4854025088074930405367 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F00AtanReduced - ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F00AtanReduced * ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (500488442450000000000) (4854025088074930405367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082F00AtanRatio = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hInt35 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4854025088074930405367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (500488442450000000000 : Int) * 4854025088074930405367 = (500488442450000000000 : Int) * 4854025088074930405367 := rfl
  have hBridge38 : ((q11EdgeS003G018082F00AtanReduced - ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F00AtanReduced * ((q11EdgeS003G018082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082F00AtanDown_exact : rdn q11EdgeS003G018082F00AtanRatio = q11EdgeS003G018082F00AtanDown := by
  have hBridge1 : q11EdgeS003G018082F00AtanRatio = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hInt2 : 0 < (4854025088074930405367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113368359671 : Int) * 4854025088074930405367 ≤ (500488442450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4338234297260115245743 rfl
  have hInt4 : (500488442450000000000 : Int) * 1099511627776 < ((113368359671 : Int)+1) * 4854025088074930405367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 515790790814815159623 rfl
  have hBridge5 : (rdn q11EdgeS003G018082F00AtanRatio) = N3.frac (113368359671) 1099511627776 := root129_rdn_cert (113368359671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113368359671 : Int) * 1099511627776 = (113368359671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082F00AtanRatio) = q11EdgeS003G018082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082F00AtanUp_exact : rup q11EdgeS003G018082F00AtanRatio = q11EdgeS003G018082F00AtanUp := by
  have hBridge1 : q11EdgeS003G018082F00AtanRatio = N3.frac (500488442450000000000) (4854025088074930405367) := rfl
  have hInt2 : 0 < (4854025088074930405367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113368359672 : Int)-1) * 4854025088074930405367 < (500488442450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4338234297260115245742 rfl
  have hInt4 : (500488442450000000000 : Int) * 1099511627776 ≤ (113368359672 : Int) * 4854025088074930405367 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 515790790814815159624 rfl
  have hBridge5 : (rup q11EdgeS003G018082F00AtanRatio) = N3.frac (113368359672) 1099511627776 := root129_rup_cert (113368359672 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F00AtanUp = N3.frac (14171044959) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113368359672 : Int) * 137438953472 = (14171044959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082F00AtanRatio) = q11EdgeS003G018082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082F00AtanH0 : Rat := ((1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G018082F00AtanH1 : Rat := ((350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G018082F00AtanH2 : Rat := ((173600465395827795118416187483439079016663288241273606179056765360414068899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G018082F00AtanH3 : Rat := ((143502675012104460468395391283919690818620858497695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082F00AtanH4 : Rat := ((13182512550990481948713767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F00AtanP1 : Rat := ((12852384974493219228241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082F00AtanP2 : Rat := ((165183799532579067472108274908574647651954081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082F00AtanP3 : Rat := ((2123005783142219256368831260730930735382916064930614188606390401521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082F00AtanP4 : Rat := ((27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082F00AtanP5 : Rat := ((350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082F00AtanP6 : Rat := ((4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082F00AtanH6_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 6 0 = q11EdgeS003G018082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082F00AtanH5_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 5 1 = q11EdgeS003G018082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12852384974493219228241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH6)) = q11EdgeS003G018082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 5 0 q11EdgeS003G018082F00AtanH6 q11EdgeS003G018082F00AtanH5 q11EdgeS003G018082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d8964ca1fa3dd21 : q11EdgeS003G018082F00AtanH4 = N3.frac (13182512550990481948713767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanH4_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 4 2 = q11EdgeS003G018082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH4 = N3.frac (13182512550990481948713767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d8964ca1fa3dd21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12852384974493219228241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12852384974493219228241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH5) = N3.frac (-12852384974493219228241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12852384974493219228241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13182512550990481948713767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH5)) = N3.frac (13182512550990481948713767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13182512550990481948713767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13182512550990481948713767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH5)) = q11EdgeS003G018082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 4 1 q11EdgeS003G018082F00AtanH5 q11EdgeS003G018082F00AtanH4 q11EdgeS003G018082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a655efd9f03595b : q11EdgeS003G018082F00AtanH3 = N3.frac (143502675012104460468395391283919690818620858497695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanH3_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 3 3 = q11EdgeS003G018082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH3 = N3.frac (143502675012104460468395391283919690818620858497695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a655efd9f03595b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH4 = N3.frac (13182512550990481948713767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d8964ca1fa3dd21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12852384974493219228241 : Int) * (13182512550990481948713767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-169426726236418347681343879284618303902351893847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH4) = N3.frac (-169426726236418347681343879284618303902351893847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-169426726236418347681343879284618303902351893847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143502675012104460468395391283919690818620858497695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH4)) = N3.frac (143502675012104460468395391283919690818620858497695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143502675012104460468395391283919690818620858497695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143502675012104460468395391283919690818620858497695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH4)) = q11EdgeS003G018082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 3 2 q11EdgeS003G018082F00AtanH4 q11EdgeS003G018082F00AtanH3 q11EdgeS003G018082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_af9463e06852de65 : q11EdgeS003G018082F00AtanH2 = N3.frac (173600465395827795118416187483439079016663288241273606179056765360414068899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanH2_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 2 4 = q11EdgeS003G018082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH2 = N3.frac (173600465395827795118416187483439079016663288241273606179056765360414068899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af9463e06852de65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH3 = N3.frac (143502675012104460468395391283919690818620858497695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a655efd9f03595b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12852384974493219228241 : Int) * (143502675012104460468395391283919690818620858497695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-263478803446450702066053018021970810051523509882534134996449713511057785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH3) = N3.frac (-263478803446450702066053018021970810051523509882534134996449713511057785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-263478803446450702066053018021970810051523509882534134996449713511057785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173600465395827795118416187483439079016663288241273606179056765360414068899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH3)) = N3.frac (173600465395827795118416187483439079016663288241273606179056765360414068899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173600465395827795118416187483439079016663288241273606179056765360414068899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173600465395827795118416187483439079016663288241273606179056765360414068899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH3)) = q11EdgeS003G018082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 2 3 q11EdgeS003G018082F00AtanH3 q11EdgeS003G018082F00AtanH2 q11EdgeS003G018082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13b4b319d699c92d : q11EdgeS003G018082F00AtanH1 = N3.frac (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanH1_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 1 5 = q11EdgeS003G018082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH1 = N3.frac (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13b4b319d699c92d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH2 = N3.frac (173600465395827795118416187483439079016663288241273606179056765360414068899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af9463e06852de65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12852384974493219228241 : Int) * (173600465395827795118416187483439079016663288241273606179056765360414068899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2231180013018367203836291370380161192194985327930714266883821022853786820204101572900563380576659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH2) = N3.frac (-2231180013018367203836291370380161192194985327930714266883821022853786820204101572900563380576659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2231180013018367203836291370380161192194985327930714266883821022853786820204101572900563380576659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH2)) = N3.frac (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH2)) = q11EdgeS003G018082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 1 4 q11EdgeS003G018082F00AtanH2 q11EdgeS003G018082F00AtanH1 q11EdgeS003G018082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce0d4dffedb9fd93 : q11EdgeS003G018082F00AtanH0 = N3.frac (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanH0_exact : hsum (-q11EdgeS003G018082F00AtanDown ^ 2) 0 6 = q11EdgeS003G018082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge8 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (-12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F00AtanH0 = N3.frac (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0d4dffedb9fd93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F00AtanH1 = N3.frac (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13b4b319d699c92d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12852384974493219228241 : Int) * (350206680913931796391342290147595937717251260860916992774378044267812467933601589180888180963958381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4500991083745358276086126658744758865301302732053813231948388596758881107152223293842496760842740335487728994113263837821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH1) = N3.frac (-4500991083745358276086126658744758865301302732053813231948388596758881107152223293842496760842740335487728994113263837821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4500991083745358276086126658744758865301302732053813231948388596758881107152223293842496760842740335487728994113263837821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH1)) = N3.frac (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F00AtanDown ^ 2)) * q11EdgeS003G018082F00AtanH1)) = q11EdgeS003G018082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F00AtanDown ^ 2) 0 5 q11EdgeS003G018082F00AtanH1 q11EdgeS003G018082F00AtanH0 q11EdgeS003G018082F00AtanH1_exact hBridge33
theorem q11EdgeS003G018082F00AtanP0_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd4cc9845e5ad536 : q11EdgeS003G018082F00AtanP1 = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP1_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP1 = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd4cc9845e5ad536
  have hBridge2 : q11EdgeS003G018082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP0 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12852384974493219228241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12852384974493219228241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP0 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 0 q11EdgeS003G018082F00AtanP0 q11EdgeS003G018082F00AtanP1 q11EdgeS003G018082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e52aac4e4863d746 : q11EdgeS003G018082F00AtanP2 = N3.frac (165183799532579067472108274908574647651954081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP2_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP2 = N3.frac (165183799532579067472108274908574647651954081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e52aac4e4863d746
  have hBridge2 : q11EdgeS003G018082F00AtanP1 = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd4cc9845e5ad536
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12852384974493219228241 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (165183799532579067472108274908574647651954081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP1 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (165183799532579067472108274908574647651954081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165183799532579067472108274908574647651954081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (165183799532579067472108274908574647651954081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP1 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 1 q11EdgeS003G018082F00AtanP1 q11EdgeS003G018082F00AtanP2 q11EdgeS003G018082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_dbea4ec84a24e1bf : q11EdgeS003G018082F00AtanP3 = N3.frac (2123005783142219256368831260730930735382916064930614188606390401521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP3_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP3 = N3.frac (2123005783142219256368831260730930735382916064930614188606390401521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbea4ec84a24e1bf
  have hBridge2 : q11EdgeS003G018082F00AtanP2 = N3.frac (165183799532579067472108274908574647651954081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e52aac4e4863d746
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (165183799532579067472108274908574647651954081 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2123005783142219256368831260730930735382916064930614188606390401521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP2 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (2123005783142219256368831260730930735382916064930614188606390401521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2123005783142219256368831260730930735382916064930614188606390401521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2123005783142219256368831260730930735382916064930614188606390401521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP2 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 2 q11EdgeS003G018082F00AtanP2 q11EdgeS003G018082F00AtanP3 q11EdgeS003G018082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9d57b9ec5fe43c5e : q11EdgeS003G018082F00AtanP4 = N3.frac (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP4_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP4 = N3.frac (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d57b9ec5fe43c5e
  have hBridge2 : q11EdgeS003G018082F00AtanP3 = N3.frac (2123005783142219256368831260730930735382916064930614188606390401521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_dbea4ec84a24e1bf
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2123005783142219256368831260730930735382916064930614188606390401521 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP3 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP3 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 3 q11EdgeS003G018082F00AtanP3 q11EdgeS003G018082F00AtanP4 q11EdgeS003G018082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4dfa8425ffcee9b5 : q11EdgeS003G018082F00AtanP5 = N3.frac (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP5_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP5 = N3.frac (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dfa8425ffcee9b5
  have hBridge2 : q11EdgeS003G018082F00AtanP4 = N3.frac (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d57b9ec5fe43c5e
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27285687628019268549480805886929934318935025276080622603397132172204895434612937732554561 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP4 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP4 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 4 q11EdgeS003G018082F00AtanP4 q11EdgeS003G018082F00AtanP5 q11EdgeS003G018082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28b28b3328255950 : q11EdgeS003G018082F00AtanP6 = N3.frac (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanP6_exact : (q11EdgeS003G018082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G018082F00AtanP6 = N3.frac (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28b28b3328255950
  have hBridge2 : q11EdgeS003G018082F00AtanP5 = N3.frac (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4dfa8425ffcee9b5
  have hBridge3 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113368359671 : Int) * (113368359671 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12852384974493219228241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F00AtanDown ^ 2) = (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanDown) := pow_two q11EdgeS003G018082F00AtanDown
  have hBridge10 : (q11EdgeS003G018082F00AtanDown ^ 2) = N3.frac (12852384974493219228241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (350686161689070374281734550604041277432281754254234748680158375522480492287868090857463767858570763037844557201 : Int) * (12852384974493219228241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F00AtanP5 * (q11EdgeS003G018082F00AtanDown ^ 2)) = N3.frac (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F00AtanP5 * (q11EdgeS003G018082F00AtanDown ^ 2)) = q11EdgeS003G018082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F00AtanDown ^ 2) 5 q11EdgeS003G018082F00AtanP5 q11EdgeS003G018082F00AtanP6 q11EdgeS003G018082F00AtanP5_exact hBridge19
def q11EdgeS003G018082F00AtanSeries : QI := ⟨((2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Rat) / (6435 * 2 ^ 520)), ((2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G018082F00AtanShifted : QI := ⟨((2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Rat) / (6435 * 2 ^ 520)), ((2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G018082F00AtanPositive : QI := ⟨((618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Rat) / (122737884521484375 * 2 ^ 520)), ((618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G018082F00AtanValue : QI := ⟨((807069836019 : Rat) / 549755813888), ((201767459005 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6fde1b458e66ea81 : q11EdgeS003G018082F00AtanSeries.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_573dba2ef6f42f16 : q11EdgeS003G018082F00AtanSeries.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanSeries_exact : atser q11EdgeS003G018082F00AtanRatio = q11EdgeS003G018082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082F00AtanRatio q11EdgeS003G018082F00AtanDown q11EdgeS003G018082F00AtanUp q11EdgeS003G018082F00AtanH0 q11EdgeS003G018082F00AtanP6 q11EdgeS003G018082F00AtanSeries
    q11EdgeS003G018082F00AtanDown_exact q11EdgeS003G018082F00AtanUp_exact q11EdgeS003G018082F00AtanH0_exact q11EdgeS003G018082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00AtanDown = N3.frac (113368359671) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082F00AtanUp = N3.frac (14171044959) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G018082F00AtanH0 = N3.frac (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce0d4dffedb9fd93
  have hBridge7 : q11EdgeS003G018082F00AtanP6 = N3.frac (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_28b28b3328255950
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113368359671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113368359671 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (113368359671 : Int) * (1273712698569274393603593863482746118927903064718411825619227992890861691791184168047831953112825486225284341132396745383299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (144398719328921506563542650913520434713397855558820102182700371391402639324098514990247518792261207765443491319741813660883649788534629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) = N3.frac (144398719328921506563542650913520434713397855558820102182700371391402639324098514990247518792261207765443491319741813660883649788534629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113368359671 : Int) * (4507153555255307696470203011847996867498173520142345036778473118755449985613568826982734157954847379501132233300628078952799599113441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) = N3.frac (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat)) = N3.frac (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((144398719328921506563542650913520434713397855558820102182700371391402639324098514990247518792261207765443491319741813660883649788534629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) - ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat))) = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((144398719328921506563542650913520434713397855558820102182700371391402639324098514990247518792261207765443491319741813660883649788534629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (510968605344610095165208472181571183255414265567065535246883663677272949860490846395292175726002463497196191576557087524922769984677192018437911 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269375421508502898644155363199352578641354972721282404820502815208672997238837978736189409936866763487637697737518533536195154102589852213528695764599916959097 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) + ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat))) = N3.frac (2269375421508502898644155363199352578641354972721282404820502815208672997238837978736189409936866763487637697737518533536195154102589852213528695764599916959097) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14171044959 : Int) * 1099511627776 - (113368359671 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082F00AtanUp - q11EdgeS003G018082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2269375421508502898644155363199352578641354972721282404820502815208672997238837978736189409936866763487637697737518533536195154102589852213528695764599916959097 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) + ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F00AtanUp - q11EdgeS003G018082F00AtanDown)) = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082F00AtanSeries.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fde1b458e66ea81
  have hBridge52 : q11EdgeS003G018082F00AtanSeries.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_573dba2ef6f42f16
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) - ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat))) = q11EdgeS003G018082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanH0) + ((q11EdgeS003G018082F00AtanDown * q11EdgeS003G018082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F00AtanUp - q11EdgeS003G018082F00AtanDown)) = q11EdgeS003G018082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d032c6e7bf0d9637 : q11EdgeS003G018082F00AtanShifted.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9895927f1402d5b : q11EdgeS003G018082F00AtanShifted.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanShifted_exact : atanS q11EdgeS003G018082F00AtanReduced = q11EdgeS003G018082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082F00AtanReduced q11EdgeS003G018082F00AtanRatio q11EdgeS003G018082F00AtanIndex q11EdgeS003G018082F00AtanSeries q11EdgeS003G018082F00AtanShifted
    q11EdgeS003G018082F00AtanIndex_exact q11EdgeS003G018082F00AtanRatio_exact q11EdgeS003G018082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00AtanSeries.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fde1b458e66ea81
  have hBridge5 : q11EdgeS003G018082F00AtanSeries.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_573dba2ef6f42f16
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082F00AtanSeries.lo) = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082F00AtanSeries.hi) = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082F00AtanShifted.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d032c6e7bf0d9637
  have hBridge17 : q11EdgeS003G018082F00AtanShifted.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9895927f1402d5b
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082F00AtanSeries.lo) = q11EdgeS003G018082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082F00AtanSeries.hi) = q11EdgeS003G018082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_961bff3a7683b1c5 : q11EdgeS003G018082F00AtanPositive.lo = N3.frac (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb28b6ff41ca721a : q11EdgeS003G018082F00AtanPositive.hi = N3.frac (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F00AtanPositive_exact : atanP q11EdgeS003G018082F00AtanMagnitude = q11EdgeS003G018082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082F00AtanMagnitude q11EdgeS003G018082F00AtanReduced q11EdgeS003G018082F00AtanShifted q11EdgeS003G018082F00AtanPositive
    q11EdgeS003G018082F00AtanReduced_exact q11EdgeS003G018082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00AtanMagnitude = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (1 : Int) * 500488442450000000000 < (4854025088074930405367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4353536645624930405366 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082F00AtanShifted.lo = N3.frac (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d032c6e7bf0d9637
  have hBridge24 : q11EdgeS003G018082F00AtanShifted.hi = N3.frac (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9895927f1402d5b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2269375421528591350565438773208293156815073997898774633868551904564451672274027245875494601702340933260851268571932019837961405720922059937024915880545894241657 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F00AtanShifted.hi) = N3.frac (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2269375421507997039724864199205139022253895217249859544697591420328778582411797478515827523998935424233668955298656309306534362585940178671243865344501663427207 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F00AtanShifted.lo) = N3.frac (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082F00AtanPositive.lo = N3.frac (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961bff3a7683b1c5
  have hBridge46 : q11EdgeS003G018082F00AtanPositive.hi = N3.frac (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb28b6ff41ca721a
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F00AtanShifted.hi) = q11EdgeS003G018082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F00AtanShifted.lo) = q11EdgeS003G018082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082F00AtanValue_exact : atanI q11EdgeS003G018082F00AtanArgument = q11EdgeS003G018082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082F00AtanArgument q11EdgeS003G018082F00AtanMagnitude q11EdgeS003G018082F00AtanPositive q11EdgeS003G018082F00AtanValue
    q11EdgeS003G018082F00AtanMagnitude_exact q11EdgeS003G018082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00AtanArgument = N3.frac (4854025088074930405367) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (0 : Int) * 500488442450000000000 ≤ (4854025088074930405367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4854025088074930405367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F00AtanPositive.lo = N3.frac (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_961bff3a7683b1c5
  have hBridge10 : q11EdgeS003G018082F00AtanPositive.hi = N3.frac (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb28b6ff41ca721a
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1614139672038 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 362687061194331648408998239365091162939689814546743566764576853649238407471713073369281616447155267965157264904629877535687421840757476694859044197100217188587535535676850176 rfl
  have hInt13 : (618468612594391416371141935367224089557175912687365438697154260574829919936985523986077318709883510758260938140247137681081704434674361085011122667853928094619722180858468651 : Int) * 1099511627776 < ((1614139672038 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58598310041901810261699274616620847950592016778998871641922745424734012125568541844195244435188597060161851342587103603198839076697973391104337303652474011412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G018082F00AtanPositive.lo) = N3.frac (1614139672038) 1099511627776 := root129_rdn_cert (1614139672038 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1614139672040 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 373295693953465501367765219286696397760487215017702419218006854803083767433610758084009411878787974602888190842225044837072940335682258911926435586103573603696921888300204031 rfl
  have hInt17 : (618468612594784221679503217837173913286709110276364939020521999768302372398912235989009190193997495834511090565868491987963118801291417541948020909240144684009232997053638357 : Int) * 1099511627776 ≤ (1614139672040 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47989677282767957302932294695015613129794616308040019188492744270888652163670857129467449003555890422430925404991936301813320581773191174036945914649117596303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G018082F00AtanPositive.hi) = N3.frac (1614139672040) 1099511627776 := root129_rup_cert (1614139672040 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082F00AtanValue.lo = N3.frac (807069836019) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G018082F00AtanValue.hi = N3.frac (201767459005) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614139672038 : Int) * 549755813888 = (807069836019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082F00AtanPositive.lo) = q11EdgeS003G018082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614139672040 : Int) * 137438953472 = (201767459005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082F00AtanPositive.hi) = q11EdgeS003G018082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082F00 : EV := ⟨⟨((656657349893 : Rat) / 1099511627776), ((328328674949 : Rat) / 549755813888)⟩, ⟨((581213225261 : Rat) / 549755813888), ((1162426450523 : Rat) / 1099511627776)⟩, ⟨((807069836019 : Rat) / 549755813888), ((201767459005 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G018082F00AtU_exact : edge q11EdgeS003G018082F00U q11EdgeS003G018082Y = q11EdgeS003G018082F00 := by
  refine q11Edge082_exact q11EdgeS003G018082F00U q11EdgeS003G018082Y q11EdgeS003G018082F00LogArgument q11EdgeS003G018082F00AtanArgument q11EdgeS003G018082F00LogValue q11EdgeS003G018082F00AtanValue q11EdgeS003G018082F00
    q11EdgeS003G018082F00LogArgument_exact q11EdgeS003G018082F00AtanArgument_exact q11EdgeS003G018082F00LogValue_exact q11EdgeS003G018082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F00U = N3.frac (14562075264224791216101) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (14562075264224791216101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14562075264224791216101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082F00LogValue.lo = N3.frac (581213225261) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G018082F00LogValue.hi = N3.frac (1162426450523) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (581213225261 : Int) * (549755813888 : Int) = (581213225261 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) = N3.frac (581213225261) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1162426450523 : Int) * (1099511627776 : Int) = (1162426450523 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) = N3.frac (1162426450523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082F00AtanValue.lo = N3.frac (807069836019) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G018082F00AtanValue.hi = N3.frac (201767459005) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((581213225261 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (31457411373 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) - (1 : Rat)) = N3.frac (31457411373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14562075264224791216101 : Int) * (31457411373 : Int) * (2796046225991734546582271426560000 : Int) = (458085192031306927229926098116673 : Int) * 5085978456903348245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) - (1 : Rat))) = N3.frac (458085192031306927229926098116673) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (807069836019 : Int) * (4368822228112085229034799104 : Int) = (1893417774269654149718203125 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.lo) = N3.frac (1893417774269654149718203125) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((458085192031306927229926098116673 : Int) * 4368822228112085229034799104 + (1893417774269654149718203125 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (1669872567563885583049576098116673 : Int) * 2796046225991734546582271426560000 * 4368822228112085229034799104 := rfl
  have hBridge57 : ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.lo)) = N3.frac (1669872567563885583049576098116673) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1162426450523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (62914822747 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) - (1 : Rat)) = N3.frac (62914822747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14562075264224791216101 : Int) * (62914822747 : Int) * (5592092451983469093164542853120000 : Int) = (916170384077175929724076987449447 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) - (1 : Rat))) = N3.frac (916170384077175929724076987449447) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1092205557028021307258699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (201767459005 : Int) * (1092205557028021307258699776 : Int) = (473354443568000047323046875 : Int) * 1017195691380669649 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.hi) = N3.frac (473354443568000047323046875) (1092205557028021307258699776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1092205557028021307258699776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((916170384077175929724076987449447 : Int) * 1092205557028021307258699776 + (473354443568000047323046875 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (3339745135145336172018076987449447 : Int) * 5592092451983469093164542853120000 * 1092205557028021307258699776 := rfl
  have hBridge77 : ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.hi)) = N3.frac (3339745135145336172018076987449447) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (656657349893 : Int) * 2796046225991734546582271426560000 ≤ (1669872567563885583049576098116673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2599793209207934285739644837429248 rfl
  have hInt80 : (1669872567563885583049576098116673 : Int) * 1099511627776 < ((656657349893 : Int)+1) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196253016783800260842626589130751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.lo))) = N3.frac (656657349893) 1099511627776 := root129_rdn_cert (656657349893 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((656657349898 : Int)-1) * 5592092451983469093164542853120000 < (3339745135145336172018076987449447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144144860294064072557275352399871 rfl
  have hInt84 : (3339745135145336172018076987449447 : Int) * 1099511627776 ≤ (656657349898 : Int) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3447947591689405020607267500720128 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.hi))) = N3.frac (656657349898) 1099511627776 := root129_rup_cert (656657349898 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082F00.g.lo = N3.frac (656657349893) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (656657349893 : Int) * 1099511627776 = (656657349893 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.lo))) = q11EdgeS003G018082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082F00.g.hi = N3.frac (328328674949) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (656657349898 : Int) * 549755813888 = (328328674949 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F00AtanValue.hi))) = q11EdgeS003G018082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082F00.l.lo = N3.frac (581213225261) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (581213225261 : Int) * 549755813888 = (581213225261 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.lo) = q11EdgeS003G018082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082F00.l.hi = N3.frac (1162426450523) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1162426450523 : Int) * 1099511627776 = (1162426450523 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F00LogValue.hi) = q11EdgeS003G018082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082F00.a.lo = N3.frac (807069836019) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (807069836019 : Int) * 549755813888 = (807069836019 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G018082F00AtanValue.lo = q11EdgeS003G018082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082F00.a.hi = N3.frac (201767459005) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (201767459005 : Int) * 137438953472 = (201767459005 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G018082F00AtanValue.hi = q11EdgeS003G018082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082F00_exact : edge (q11EdgeS003G018082X + frequencyEdge 0) q11EdgeS003G018082Y = q11EdgeS003G018082F00 := by
  rw [q11EdgeS003G018082F00U_exact]
  exact q11EdgeS003G018082F00AtU_exact

end Li2Lean.P0.Q11Data
end
