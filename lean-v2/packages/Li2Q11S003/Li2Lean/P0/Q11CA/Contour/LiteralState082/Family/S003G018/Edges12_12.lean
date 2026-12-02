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
def q11EdgeS003G018082F03U : Rat := ((29820010634934835951101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082F03LogArgument : Rat := ((891487432396860960620651066271538911263112201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082F03AtanArgument : Rat := ((9940003544978278650367 : Rat) / 500488442450000000000)
theorem q11EdgeS003G018082F03U_exact : q11EdgeS003G018082X + frequencyEdge 3 = q11EdgeS003G018082F03U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 2 + (7 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (29820010634934835951101 : Int) * 5085978456903348245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G018082X + frequencyEdge 3) = N3.frac (29820010634934835951101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082F03U = N3.frac (29820010634934835951101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29820010634934835951101 : Int) * 5085978456903348245000 = (29820010634934835951101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X + frequencyEdge 3) = q11EdgeS003G018082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082F03LogArgument_exact : q11EdgeS003G018082F03U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082F03LogArgument := by
  have hBridge1 : q11EdgeS003G018082F03U = N3.frac (29820010634934835951101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29820010634934835951101 : Int) * (29820010634934835951101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (889233034267626717962628566271538911263112201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082F03U * q11EdgeS003G018082F03U) = N3.frac (889233034267626717962628566271538911263112201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03U ^ 2) = (q11EdgeS003G018082F03U * q11EdgeS003G018082F03U) := pow_two q11EdgeS003G018082F03U
  have hBridge8 : (q11EdgeS003G018082F03U ^ 2) = N3.frac (889233034267626717962628566271538911263112201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((889233034267626717962628566271538911263112201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082F03U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082F03LogArgument = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 = (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082F03U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082F03AtanArgument_exact : q11EdgeS003G018082F03U / q11EdgeS003G018082Y = q11EdgeS003G018082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G018082F03U = N3.frac (29820010634934835951101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29820010634934835951101 : Int) * 1017195691380669649 * (500488442450000000000 : Int) = (9940003544978278650367 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082F03U / q11EdgeS003G018082Y) = N3.frac (9940003544978278650367) (500488442450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082F03AtanArgument = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hInt10 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9940003544978278650367 : Int) * 500488442450000000000 = (9940003544978278650367 : Int) * 500488442450000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082F03U / q11EdgeS003G018082Y) = q11EdgeS003G018082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082F03LogK : Int := 5
def q11EdgeS003G018082F03LogDown : Rat := ((1184175416453 : Rat) / 1099511627776)
def q11EdgeS003G018082F03LogUp : Rat := ((592087708227 : Rat) / 549755813888)
def q11EdgeS003G018082F03LogY : Rat := ((84663788677 : Rat) / 2283687044229)
theorem q11EdgeS003G018082F03LogK_exact : logRed q11EdgeS003G018082F03LogArgument = q11EdgeS003G018082F03LogK := by
  have hBridge1 : q11EdgeS003G018082F03LogArgument = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2900345226296899883175668696994936502727801 : Int) * 891487432396860960620651066271538911263112201 + (-99957615492469816517300214402041533457097809 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082F03LogArgument.num = (891487432396860960620651066271538911263112201 : Int) ∧ q11EdgeS003G018082F03LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (2900345226296899883175668696994936502727801) (-99957615492469816517300214402041533457097809) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 891487432396860960620651066271538911263112201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (891487432396860960620651066271538911263112201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 891487432396860960620651066271538911263112201 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (891487432396860960620651066271538911263112201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082F03LogArgument / pow2z (5 : Int)) = N3.frac (891487432396860960620651066271538911263112201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (827749659650718827567579439735826560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827749659650718827567579439735826560799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (891487432396860960620651066271538911263112201 : Int) * 3 ≤ (4 : Int) * 827749659650718827567579439735826560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 636536341412292428408364560128689509410663397 rfl
  have hBridge42 : (q11EdgeS003G018082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (827749659650718827567579439735826560800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 827749659650718827567579439735826560799999999 rfl
  have hInt45 : (2 : Int) * 827749659650718827567579439735826560800000000 ≤ (891487432396860960620651066271538911263112201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018962977889145226726794319342963612189336603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G018082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 891487432396860960620651066271538911263112201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G018082F03LogDown_exact : rdn (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK) = q11EdgeS003G018082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogArgument = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (827749659650718827567579439735826560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891487432396860960620651066271538911263112201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK) = N3.frac (891487432396860960620651066271538911263112201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (827749659650718827567579439735826560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1184175416453 : Int) * 827749659650718827567579439735826560800000000 ≤ (891487432396860960620651066271538911263112201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800373889112809066796965603908591502836094976 rfl
  have hInt18 : (891487432396860960620651066271538911263112201 : Int) * 1099511627776 < ((1184175416453 : Int)+1) * 827749659650718827567579439735826560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27375770537909760770613835827235057963905023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK)) = N3.frac (1184175416453) 1099511627776 := root129_rdn_cert (1184175416453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F03LogDown = N3.frac (1184175416453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1184175416453 : Int) * 1099511627776 = (1184175416453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK)) = q11EdgeS003G018082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F03LogUp_exact : rup (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK) = q11EdgeS003G018082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G018082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G018082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogArgument = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (827749659650718827567579439735826560800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (891487432396860960620651066271538911263112201 : Int) * 1 * (827749659650718827567579439735826560800000000 : Int) = (891487432396860960620651066271538911263112201 : Int) * 25867176864084963361486857491744580025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK) = N3.frac (891487432396860960620651066271538911263112201) (827749659650718827567579439735826560800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (827749659650718827567579439735826560800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1184175416454 : Int)-1) * 827749659650718827567579439735826560800000000 < (891487432396860960620651066271538911263112201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800373889112809066796965603908591502836094975 rfl
  have hInt18 : (891487432396860960620651066271538911263112201 : Int) * 1099511627776 ≤ (1184175416454 : Int) * 827749659650718827567579439735826560800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27375770537909760770613835827235057963905024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK)) = N3.frac (1184175416454) 1099511627776 := root129_rup_cert (1184175416454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082F03LogUp = N3.frac (592087708227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1184175416454 : Int) * 549755813888 = (592087708227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082F03LogArgument / pow2z q11EdgeS003G018082F03LogK)) = q11EdgeS003G018082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082F03LogY_exact : logCoordinate q11EdgeS003G018082F03LogDown = q11EdgeS003G018082F03LogY := by
  have hBridge1 : q11EdgeS003G018082F03LogDown = N3.frac (1184175416453) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1184175416453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (84663788677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082F03LogDown - (1 : Rat)) = N3.frac (84663788677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1184175416453 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2283687044229 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082F03LogDown + (1 : Rat)) = N3.frac (2283687044229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84663788677 : Int) * 1099511627776 * (2283687044229 : Int) = (84663788677 : Int) * 1099511627776 * (2283687044229 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082F03LogDown - (1 : Rat)) / (q11EdgeS003G018082F03LogDown + (1 : Rat))) = N3.frac (84663788677) (2283687044229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082F03LogDown = ((q11EdgeS003G018082F03LogDown - (1 : Rat)) / (q11EdgeS003G018082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082F03LogDown = N3.frac (84663788677) (2283687044229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt23 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84663788677 : Int) * 2283687044229 = (84663788677 : Int) * 2283687044229 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082F03LogDown = q11EdgeS003G018082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082F03LogH0 : Rat := ((495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804 : Rat) / 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795)
def q11EdgeS003G018082F03LogH1 : Rat := ((31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921 : Rat) / 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995)
def q11EdgeS003G018082F03LogH2 : Rat := ((3644312473950320110080712584064808372045208338767628532826909141577349016864 : Rat) / 18203672065601208945680650954276037300210550281716494903586110051769474392195)
def q11EdgeS003G018082F03LogH3 : Rat := ((99834883875555433625949329548494303375457609094765 : Rat) / 698097082066345273580573803561750608887112843143679)
def q11EdgeS003G018082F03LogH4 : Rat := ((2127111232955242446108956 : Rat) / 19122497225257750874749617)
def q11EdgeS003G018082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F03LogP1 : Rat := ((7167957113143713410329 : Rat) / 5215226515979386602204441)
def q11EdgeS003G018082F03LogP2 : Rat := ((51379609175867557892623139984662391523888241 : Rat) / 27198587612974491178463914424483789956640760122481)
def q11EdgeS003G018082F03LogP3 : Rat := ((368286835062703868398402434353437212066021819532615235384371041289 : Rat) / 141846795316373056719589487955397693248393898299089570677294364039762138121)
def q11EdgeS003G018082F03LogP4 : Rat := ((2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081 : Rat) / 739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361)
def q11EdgeS003G018082F03LogP5 : Rat := ((18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649 : Rat) / 3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201)
def q11EdgeS003G018082F03LogP6 : Rat := ((135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521 : Rat) / 20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641)
theorem q11EdgeS003G018082F03LogH6_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 6 0 = q11EdgeS003G018082F03LogH6 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082F03LogH5_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 5 1 = q11EdgeS003G018082F03LogH5 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5215226515979386602204441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH6)) = q11EdgeS003G018082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 5 0 q11EdgeS003G018082F03LogH6 q11EdgeS003G018082F03LogH5 q11EdgeS003G018082F03LogH6_exact hBridge32
theorem q11EdgeS003G018082F03LogH4_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 4 2 = q11EdgeS003G018082F03LogH4 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH4 = N3.frac (2127111232955242446108956) (19122497225257750874749617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57367491675773252624248851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (1 : Int) * (57367491675773252624248851 : Int) = (7167957113143713410329 : Int) * 5215226515979386602204441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH5) = N3.frac (7167957113143713410329) (57367491675773252624248851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57367491675773252624248851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19122497225257750874749617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57367491675773252624248851 + (7167957113143713410329 : Int) * 9) * (19122497225257750874749617 : Int) = (2127111232955242446108956 : Int) * 9 * 57367491675773252624248851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH5)) = N3.frac (2127111232955242446108956) (19122497225257750874749617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19122497225257750874749617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19122497225257750874749617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2127111232955242446108956 : Int) * 19122497225257750874749617 = (2127111232955242446108956 : Int) * 19122497225257750874749617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH5)) = q11EdgeS003G018082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 4 1 q11EdgeS003G018082F03LogH5 q11EdgeS003G018082F03LogH4 q11EdgeS003G018082F03LogH5_exact hBridge32
theorem q11EdgeS003G018082F03LogH3_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 3 3 = q11EdgeS003G018082F03LogH3 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH3 = N3.frac (99834883875555433625949329548494303375457609094765) (698097082066345273580573803561750608887112843143679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH4 = N3.frac (2127111232955242446108956) (19122497225257750874749617) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19122497225257750874749617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99728154580906467654367686223107229841016120449097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (2127111232955242446108956 : Int) * (99728154580906467654367686223107229841016120449097 : Int) = (15247042092709424511663332198153362063069806524 : Int) * 5215226515979386602204441 * 19122497225257750874749617 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH4) = N3.frac (15247042092709424511663332198153362063069806524) (99728154580906467654367686223107229841016120449097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99728154580906467654367686223107229841016120449097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (698097082066345273580573803561750608887112843143679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99728154580906467654367686223107229841016120449097 + (15247042092709424511663332198153362063069806524 : Int) * 7) * (698097082066345273580573803561750608887112843143679 : Int) = (99834883875555433625949329548494303375457609094765 : Int) * 7 * 99728154580906467654367686223107229841016120449097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH4)) = N3.frac (99834883875555433625949329548494303375457609094765) (698097082066345273580573803561750608887112843143679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (698097082066345273580573803561750608887112843143679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (698097082066345273580573803561750608887112843143679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99834883875555433625949329548494303375457609094765 : Int) * 698097082066345273580573803561750608887112843143679 = (99834883875555433625949329548494303375457609094765 : Int) * 698097082066345273580573803561750608887112843143679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH4)) = q11EdgeS003G018082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 3 2 q11EdgeS003G018082F03LogH4 q11EdgeS003G018082F03LogH3 q11EdgeS003G018082F03LogH4_exact hBridge32
theorem q11EdgeS003G018082F03LogH2_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 2 4 = q11EdgeS003G018082F03LogH2 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH2 = N3.frac (3644312473950320110080712584064808372045208338767628532826909141577349016864) (18203672065601208945680650954276037300210550281716494903586110051769474392195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH3 = N3.frac (99834883875555433625949329548494303375457609094765) (698097082066345273580573803561750608887112843143679) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698097082066345273580573803561750608887112843143679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3640734413120241789136130190855207460042110056343298980717222010353894878439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (99834883875555433625949329548494303375457609094765 : Int) * (3640734413120241789136130190855207460042110056343298980717222010353894878439 : Int) = (715612166015664188916478641920182400619656484865910421937426244690827685 : Int) * 5215226515979386602204441 * 698097082066345273580573803561750608887112843143679 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH3) = N3.frac (715612166015664188916478641920182400619656484865910421937426244690827685) (3640734413120241789136130190855207460042110056343298980717222010353894878439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3640734413120241789136130190855207460042110056343298980717222010353894878439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18203672065601208945680650954276037300210550281716494903586110051769474392195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3640734413120241789136130190855207460042110056343298980717222010353894878439 + (715612166015664188916478641920182400619656484865910421937426244690827685 : Int) * 5) * (18203672065601208945680650954276037300210550281716494903586110051769474392195 : Int) = (3644312473950320110080712584064808372045208338767628532826909141577349016864 : Int) * 5 * 3640734413120241789136130190855207460042110056343298980717222010353894878439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH3)) = N3.frac (3644312473950320110080712584064808372045208338767628532826909141577349016864) (18203672065601208945680650954276037300210550281716494903586110051769474392195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18203672065601208945680650954276037300210550281716494903586110051769474392195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18203672065601208945680650954276037300210550281716494903586110051769474392195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3644312473950320110080712584064808372045208338767628532826909141577349016864 : Int) * 18203672065601208945680650954276037300210550281716494903586110051769474392195 = (3644312473950320110080712584064808372045208338767628532826909141577349016864 : Int) * 18203672065601208945680650954276037300210550281716494903586110051769474392195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH3)) = q11EdgeS003G018082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 2 3 q11EdgeS003G018082F03LogH3 q11EdgeS003G018082F03LogH2 q11EdgeS003G018082F03LogH3_exact hBridge32
theorem q11EdgeS003G018082F03LogH1_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 1 5 = q11EdgeS003G018082F03LogH1 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH1 = N3.frac (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921) (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH2 = N3.frac (3644312473950320110080712584064808372045208338767628532826909141577349016864) (18203672065601208945680650954276037300210550281716494903586110051769474392195) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18203672065601208945680650954276037300210550281716494903586110051769474392195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (3644312473950320110080712584064808372045208338767628532826909141577349016864 : Int) * (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) = (26122275520170560815615902248596883520285821181736824114946002016694484764910172467184620772788256 : Int) * 5215226515979386602204441 * 18203672065601208945680650954276037300210550281716494903586110051769474392195 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH2) = N3.frac (26122275520170560815615902248596883520285821181736824114946002016694484764910172467184620772788256) (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 + (26122275520170560815615902248596883520285821181736824114946002016694484764910172467184620772788256 : Int) * 3) * (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) = (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921 : Int) * 3 * 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH2)) = N3.frac (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921) (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921 : Int) * 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 = (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921 : Int) * 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH2)) = q11EdgeS003G018082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 1 4 q11EdgeS003G018082F03LogH2 q11EdgeS003G018082F03LogH1 q11EdgeS003G018082F03LogH2_exact hBridge32
theorem q11EdgeS003G018082F03LogH0_exact : hsum (q11EdgeS003G018082F03LogY ^ 2) 0 6 = q11EdgeS003G018082F03LogH0 := by
  have hBridge1 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt2 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge6 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge8 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082F03LogH0 = N3.frac (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804) (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082F03LogH1 = N3.frac (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921) (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995) := rfl
  have hInt19 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7167957113143713410329 : Int) * (31671546690425729507996279774370661693689432626238468824347431171621396281556067035072744449307700921 : Int) * (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) = (227020288383900342810331158786720052227617410247904734584615726011859627820995872356401680924277242499766115835439284213009 : Int) * 5215226515979386602204441 * 94936273244716676841541991616366194430507440415170196000697455508814105390373470587816679485604737995 := rfl
  have hBridge23 : ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH1) = N3.frac (227020288383900342810331158786720052227617410247904734584615726011859627820995872356401680924277242499766115835439284213009) (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 + (227020288383900342810331158786720052227617410247904734584615726011859627820995872356401680924277242499766115835439284213009 : Int) * 1) * (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) = (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804 : Int) * 1 * 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH1)) = N3.frac (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804) (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804 : Int) * 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 = (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804 : Int) * 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082F03LogY ^ 2) * q11EdgeS003G018082F03LogH1)) = q11EdgeS003G018082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 0 5 q11EdgeS003G018082F03LogH1 q11EdgeS003G018082F03LogH0 q11EdgeS003G018082F03LogH1_exact hBridge32
theorem q11EdgeS003G018082F03LogP0_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F03LogP0 := by
  have hBridge1 : q11EdgeS003G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082F03LogP1_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F03LogP1 := by
  have hBridge1 : q11EdgeS003G018082F03LogP1 = N3.frac (7167957113143713410329) (5215226515979386602204441) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7167957113143713410329 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 1 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP0 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7167957113143713410329 : Int) * 5215226515979386602204441 = (7167957113143713410329 : Int) * 5215226515979386602204441 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP0 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 0 q11EdgeS003G018082F03LogP0 q11EdgeS003G018082F03LogP1 q11EdgeS003G018082F03LogP0_exact hBridge19
theorem q11EdgeS003G018082F03LogP2_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F03LogP2 := by
  have hBridge1 : q11EdgeS003G018082F03LogP2 = N3.frac (51379609175867557892623139984662391523888241) (27198587612974491178463914424483789956640760122481) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP1 = N3.frac (7167957113143713410329) (5215226515979386602204441) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27198587612974491178463914424483789956640760122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7167957113143713410329 : Int) * (7167957113143713410329 : Int) * (27198587612974491178463914424483789956640760122481 : Int) = (51379609175867557892623139984662391523888241 : Int) * 5215226515979386602204441 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP1 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (51379609175867557892623139984662391523888241) (27198587612974491178463914424483789956640760122481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27198587612974491178463914424483789956640760122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27198587612974491178463914424483789956640760122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51379609175867557892623139984662391523888241 : Int) * 27198587612974491178463914424483789956640760122481 = (51379609175867557892623139984662391523888241 : Int) * 27198587612974491178463914424483789956640760122481 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP1 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 1 q11EdgeS003G018082F03LogP1 q11EdgeS003G018082F03LogP2 q11EdgeS003G018082F03LogP1_exact hBridge19
theorem q11EdgeS003G018082F03LogP3_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F03LogP3 := by
  have hBridge1 : q11EdgeS003G018082F03LogP3 = N3.frac (368286835062703868398402434353437212066021819532615235384371041289) (141846795316373056719589487955397693248393898299089570677294364039762138121) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP2 = N3.frac (51379609175867557892623139984662391523888241) (27198587612974491178463914424483789956640760122481) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (27198587612974491178463914424483789956640760122481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (141846795316373056719589487955397693248393898299089570677294364039762138121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51379609175867557892623139984662391523888241 : Int) * (7167957113143713410329 : Int) * (141846795316373056719589487955397693248393898299089570677294364039762138121 : Int) = (368286835062703868398402434353437212066021819532615235384371041289 : Int) * 27198587612974491178463914424483789956640760122481 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP2 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (368286835062703868398402434353437212066021819532615235384371041289) (141846795316373056719589487955397693248393898299089570677294364039762138121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141846795316373056719589487955397693248393898299089570677294364039762138121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (141846795316373056719589487955397693248393898299089570677294364039762138121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368286835062703868398402434353437212066021819532615235384371041289 : Int) * 141846795316373056719589487955397693248393898299089570677294364039762138121 = (368286835062703868398402434353437212066021819532615235384371041289 : Int) * 141846795316373056719589487955397693248393898299089570677294364039762138121 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP2 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 2 q11EdgeS003G018082F03LogP2 q11EdgeS003G018082F03LogP3 q11EdgeS003G018082F03LogP2_exact hBridge19
theorem q11EdgeS003G018082F03LogP4_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F03LogP4 := by
  have hBridge1 : q11EdgeS003G018082F03LogP4 = N3.frac (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081) (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP3 = N3.frac (368286835062703868398402434353437212066021819532615235384371041289) (141846795316373056719589487955397693248393898299089570677294364039762138121) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (141846795316373056719589487955397693248393898299089570677294364039762138121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (368286835062703868398402434353437212066021819532615235384371041289 : Int) * (7167957113143713410329 : Int) * (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 : Int) = (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081 : Int) * 141846795316373056719589487955397693248393898299089570677294364039762138121 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP3 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081) (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081 : Int) * 739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 = (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081 : Int) * 739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP3 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 3 q11EdgeS003G018082F03LogP3 q11EdgeS003G018082F03LogP4 q11EdgeS003G018082F03LogP3_exact hBridge19
theorem q11EdgeS003G018082F03LogP5_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F03LogP5 := by
  have hBridge1 : q11EdgeS003G018082F03LogP5 = N3.frac (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649) (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP4 = N3.frac (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081) (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2639864239064893751545079752643591045323838534801193695554729614759975274147351058074081 : Int) * (7167957113143713410329 : Int) * (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 : Int) = (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649 : Int) * 739763168140649429934093441166489826731226808429897631174265887081668353691221848736233866121595361 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP4 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649) (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649 : Int) * 3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 = (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649 : Int) * 3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP4 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 4 q11EdgeS003G018082F03LogP4 q11EdgeS003G018082F03LogP5 q11EdgeS003G018082F03LogP4_exact hBridge19
theorem q11EdgeS003G018082F03LogP6_exact : (q11EdgeS003G018082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F03LogP6 := by
  have hBridge1 : q11EdgeS003G018082F03LogP6 = N3.frac (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521) (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641) := rfl
  have hBridge2 : q11EdgeS003G018082F03LogP5 = N3.frac (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649) (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201) := rfl
  have hBridge3 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hInt4 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge8 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge10 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge9.trans hBridge8
  have hInt11 : (3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18922433650138921527578395580088495211424812036380409234979506718918779314431278448249617513105565711232582649 : Int) * (7167957113143713410329 : Int) * (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 : Int) = (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521 : Int) * 3858032490032032291993182041973301643246141214677810982701943176114143007215187265909969383397229507183833502252518399198201 * 5215226515979386602204441 := rfl
  have hBridge15 : (q11EdgeS003G018082F03LogP5 * (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521) (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521 : Int) * 20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 = (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521 : Int) * 20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 := rfl
  have hBridge19 : (q11EdgeS003G018082F03LogP5 * (q11EdgeS003G018082F03LogY ^ 2)) = q11EdgeS003G018082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03LogY ^ 2) 5 q11EdgeS003G018082F03LogP5 q11EdgeS003G018082F03LogP6 q11EdgeS003G018082F03LogP5_exact hBridge19
def q11EdgeS003G018082F03LogPositive : QI := ⟨((3892179328483 : Rat) / 1099511627776), ((3892179328485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F03LogPositive_exact : logPos q11EdgeS003G018082F03LogArgument q11EdgeS003G018082F03LogK = q11EdgeS003G018082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082F03LogArgument q11EdgeS003G018082F03LogK q11EdgeS003G018082F03LogDown q11EdgeS003G018082F03LogUp q11EdgeS003G018082F03LogY q11EdgeS003G018082F03LogH0 q11EdgeS003G018082F03LogP6 q11EdgeS003G018082F03LogPositive
    q11EdgeS003G018082F03LogDown_exact q11EdgeS003G018082F03LogUp_exact q11EdgeS003G018082F03LogY_exact q11EdgeS003G018082F03LogH0_exact q11EdgeS003G018082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03LogDown = N3.frac (1184175416453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082F03LogUp = N3.frac (592087708227) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082F03LogY = N3.frac (84663788677) (2283687044229) := rfl
  have hBridge7 : q11EdgeS003G018082F03LogH0 = N3.frac (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804) (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795) := rfl
  have hBridge8 : q11EdgeS003G018082F03LogP6 = N3.frac (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521) (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1184175416453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184175416452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2283687044229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2283687044228 rfl
  have hInt15 : (0 : Int) * 2283687044229 ≤ (84663788677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84663788677 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84663788677 : Int) * (495341189842494711148602026545360430935482406627233647514667323327326878887103361664135805883568730664425065571575300514648804 : Int) * (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) = (41937461819838711139175397919410339879519335895739493846285700520142035373399691952588696919155556279578013553253719460764995684726792308 : Int) * 2283687044229 * 495114169554110810805791695386573710883254789216985742780082707601315019259282365791779404202644453421925299455739861230435795 := rfl
  have hBridge21 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0) = N3.frac (41937461819838711139175397919410339879519335895739493846285700520142035373399691952588696919155556279578013553253719460764995684726792308) (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41937461819838711139175397919410339879519335895739493846285700520142035373399691952588696919155556279578013553253719460764995684726792308 : Int) * (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) = (83874923639677422278350795838820679759038671791478987692571401040284070746799383905177393838311112559156027106507438921529991369453584616 : Int) * 1 * 1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) = N3.frac (83874923639677422278350795838820679759038671791478987692571401040284070746799383905177393838311112559156027106507438921529991369453584616) (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (45948955641277463395768415142725829796519698002334312227121314220230027014632151215603629894921287661534548553553339298464915376283578295494558251129042678240789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84663788677 : Int) * (135635192880503243473340078320769495873915658195312614770638279423428706685156932901653107883499762133196739496411973211590142781521 : Int) * (45948955641277463395768415142725829796519698002334312227121314220230027014632151215603629894921287661534548553553339298464915376283578295494558251129042678240789 : Int) = (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 2283687044229 * 20120513341525033340145876182425118733013377735164945274247718573310476538896566988710523180822747555564859334258668461806836041466727715953481410641 := rfl
  have hBridge31 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) = N3.frac (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717) (45948955641277463395768415142725829796519698002334312227121314220230027014632151215603629894921287661534548553553339298464915376283578295494558251129042678240789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2283687044229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (84663788677 : Int) * (84663788677 : Int) * (5215226515979386602204441 : Int) = (7167957113143713410329 : Int) * 2283687044229 * 2283687044229 := rfl
  have hBridge36 : (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) = N3.frac (7167957113143713410329) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082F03LogY ^ 2) = (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogY) := pow_two q11EdgeS003G018082F03LogY
  have hBridge38 : (q11EdgeS003G018082F03LogY ^ 2) = N3.frac (7167957113143713410329) (5215226515979386602204441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5215226515979386602204441 - (7167957113143713410329 : Int) * 1) * (5215226515979386602204441 : Int) = (5208058558866242888794112 : Int) * 1 * 5215226515979386602204441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2)) = N3.frac (5208058558866242888794112) (5215226515979386602204441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45948955641277463395768415142725829796519698002334312227121314220230027014632151215603629894921287661534548553553339298464915376283578295494558251129042678240789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5215226515979386602204441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (45885802076917168683534879347192810383388748246680867270319579696996168081262484187024952279124492601272283356246796619950513694700392405206423846983525097013248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5208058558866242888794112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 5215226515979386602204441 * (45885802076917168683534879347192810383388748246680867270319579696996168081262484187024952279124492601272283356246796619950513694700392405206423846983525097013248 : Int) = (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 45948955641277463395768415142725829796519698002334312227121314220230027014632151215603629894921287661534548553553339298464915376283578295494558251129042678240789 * (5208058558866242888794112 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))) = N3.frac (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717) (45885802076917168683534879347192810383388748246680867270319579696996168081262484187024952279124492601272283356246796619950513694700392405206423846983525097013248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (45885802076917168683534879347192810383388748246680867270319579696996168081262484187024952279124492601272283356246796619950513694700392405206423846983525097013248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * (22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 : Int) = (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 1 * 45885802076917168683534879347192810383388748246680867270319579696996168081262484187024952279124492601272283356246796619950513694700392405206423846983525097013248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2)))) = N3.frac (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717) (22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G018082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G018082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G018082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((592087708227 : Int) * 1099511627776 - (1184175416453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1184175416453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1184175416453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1184175416453 : Int) = (1 : Int) * 1099511627776 * (1184175416453 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) / q11EdgeS003G018082F03LogDown) = N3.frac (1) (1184175416453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((83874923639677422278350795838820679759038671791478987692571401040284070746799383905177393838311112559156027106507438921529991369453584616 : Int) * 22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 - (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055) * (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) = (655238270903811840989641784856301035653515880108334372997574444098374531368669857293101209477410551448795670309757980495267381243719752982039425128627498006350443 : Int) * 1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 * 22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) = N3.frac (655238270903811840989641784856301035653515880108334372997574444098374531368669857293101209477410551448795670309757980495267381243719752982039425128627498006350443) (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((655238270903811840989641784856301035653515880108334372997574444098374531368669857293101209477410551448795670309757980495267381243719752982039425128627498006350443 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) * (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Int) = (596392480289461600619476206095074498432944805027618399048221782599708745598328477777653129779998815264328722736067269600720627468914120889759934225552785908369107499590235526783 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogK : Rat) * L2.lo)) = N3.frac (596392480289461600619476206095074498432944805027618399048221782599708745598328477777653129779998815264328722736067269600720627468914120889759934225552785908369107499590235526783) (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((83874923639677422278350795838820679759038671791478987692571401040284070746799383905177393838311112559156027106507438921529991369453584616 : Int) * 22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 + (11483389307199061518839943874304257618697018721969310408893628113512045425567543739767027149808906596424735479189642699718652855590950924637717 : Int) * 1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055) * (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) = (655238270903811849831851551399578405160272663322612739394278860014743546216763504697376187164419231069406575662616059742313700219744631765402123933659709977392533 : Int) * 1130685814424923260405413070591639253338616138478046592250281155694202366885734754906731088849935772380517851736514266101668551737109777055 * 22942901038458584341767439673596405191694374123340433635159789848498084040631242093512476139562246300636141678123398309975256847350196202603211923491762548506624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) = N3.frac (655238270903811849831851551399578405160272663322612739394278860014743546216763504697376187164419231069406575662616059742313700219744631765402123933659709977392533) (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1184175416453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((655238270903811849831851551399578405160272663322612739394278860014743546216763504697376187164419231069406575662616059742313700219744631765402123933659709977392533 : Int) * 1184175416453 + (1 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) * (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) = (655238270911271063033781029211931850289839941347499853831902182630058804498509450311579104245386888884769562251914989776109548793610781408782712194031795010270613 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 * 1184175416453 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) / q11EdgeS003G018082F03LogDown)) = N3.frac (655238270911271063033781029211931850289839941347499853831902182630058804498509450311579104245386888884769562251914989776109548793610781408782712194031795010270613) (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((655238270911271063033781029211931850289839941347499853831902182630058804498509450311579104245386888884769562251914989776109548793610781408782712194031795010270613 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240) * (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Int) = (596392480289603873989995926722948178347309169319969903580622665486959924490035367664067404120555751117638075773154029805218284105729736928529573364662462740452453922791255632257 : Int) * 8833016899806554971580464274334615998802334037486066949536519091671762355643028206002303313731464825744914546077508349340473886229825538002236590544328581175050240 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) / q11EdgeS003G018082F03LogDown)) + ((q11EdgeS003G018082F03LogK : Rat) * L2.hi)) = N3.frac (596392480289603873989995926722948178347309169319969903580622665486959924490035367664067404120555751117638075773154029805218284105729736928529573364662462740452453922791255632257) (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3892179328483 : Int) * 168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 ≤ (596392480289461600619476206095074498432944805027618399048221782599708745598328477777653129779998815264328722736067269600720627468914120889759934225552785908369107499590235526783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165981933116611917280739117529257874170661632872834719300958080619930517738255823615128161983807306215947532124085871008136407124635338951410027658752153868389117048401174724608 rfl
  have hInt114 : (596392480289461600619476206095074498432944805027618399048221782599708745598328477777653129779998815264328722736067269600720627468914120889759934225552785908369107499590235526783 : Int) * 1099511627776 < ((3892179328483 : Int)+1) * 168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494493957945481926957115730603423413916576765495109906205140580473885102225518815030516332909170715527430989269924839574657905077825149279604576666710976410882951598825275391 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogK : Rat) * L2.lo))) = N3.frac (3892179328483) 1099511627776 := root129_rdn_cert (3892179328483 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3892179328485 : Int)-1) * 168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 < (596392480289603873989995926722948178347309169319969903580622665486959924490035367664067404120555751117638075773154029805218284105729736928529573364662462740452453922791255632257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153936731251370516735197444619355044036936518417241366834881240815140240983525009252554998146073143577185578396127160283092982058741228981320472460608536098650105681822122770431 rfl
  have hInt118 : (596392480289603873989995926722948178347309169319969903580622665486959924490035367664067404120555751117638075773154029805218284105729736928529573364662462740452453922791255632257 : Int) * 1099511627776 ≤ (3892179328485 : Int) * 168476427074557399207696233259861297584578209638329829207163221200404402840481342430158678316716476931474963113355795847711065029713164100689632235418864844800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14539695823186882472498788640506253547641691221088462372281980385264161856956333177603680170643333354289384717228635564618082970971935119369159774810328746149894318177877229568 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) / q11EdgeS003G018082F03LogDown)) + ((q11EdgeS003G018082F03LogK : Rat) * L2.hi))) = N3.frac (3892179328485) 1099511627776 := root129_rup_cert (3892179328485 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082F03LogPositive.lo = N3.frac (3892179328483) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G018082F03LogPositive.hi = N3.frac (3892179328485) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3892179328483 : Int) * 1099511627776 = (3892179328483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogK : Rat) * L2.lo))) = q11EdgeS003G018082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3892179328485 : Int) * 1099511627776 = (3892179328485 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082F03LogY * q11EdgeS003G018082F03LogP6) / ((1 : Rat) - (q11EdgeS003G018082F03LogY ^ 2))))) + ((q11EdgeS003G018082F03LogUp - q11EdgeS003G018082F03LogDown) / q11EdgeS003G018082F03LogDown)) + ((q11EdgeS003G018082F03LogK : Rat) * L2.hi))) = q11EdgeS003G018082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082F03LogValue : QI := ⟨((3892179328483 : Rat) / 1099511627776), ((3892179328485 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082F03LogValue_exact : logI q11EdgeS003G018082F03LogArgument = q11EdgeS003G018082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082F03LogArgument q11EdgeS003G018082F03LogK q11EdgeS003G018082F03LogPositive q11EdgeS003G018082F03LogValue q11EdgeS003G018082F03LogK_exact q11EdgeS003G018082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03LogArgument = N3.frac (891487432396860960620651066271538911263112201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (891487432396860960620651066271538911263112201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 891487432396860960620651066271538911263112200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F03LogPositive.lo = N3.frac (3892179328483) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082F03LogPositive.hi = N3.frac (3892179328485) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082F03LogValue.lo = N3.frac (3892179328483) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082F03LogValue.hi = N3.frac (3892179328485) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3892179328483 : Int) * 1099511627776 = (3892179328483 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082F03LogPositive.lo = q11EdgeS003G018082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3892179328485 : Int) * 1099511627776 = (3892179328485 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082F03LogPositive.hi = q11EdgeS003G018082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082F03AtanMagnitude : Rat := ((9940003544978278650367 : Rat) / 500488442450000000000)
def q11EdgeS003G018082F03AtanReduced : Rat := ((500488442450000000000 : Rat) / 9940003544978278650367)
def q11EdgeS003G018082F03AtanRatio : Rat := ((500488442450000000000 : Rat) / 9940003544978278650367)
def q11EdgeS003G018082F03AtanDown : Rat := ((55361435189 : Rat) / 1099511627776)
def q11EdgeS003G018082F03AtanUp : Rat := ((27680717595 : Rat) / 549755813888)
def q11EdgeS003G018082F03AtanIndex : Nat := 0
theorem q11EdgeS003G018082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082F03AtanArgument = q11EdgeS003G018082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082F03AtanArgument = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (0 : Int) * 500488442450000000000 ≤ (9940003544978278650367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9940003544978278650367 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082F03AtanMagnitude = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9940003544978278650367 : Int) * 500488442450000000000 = (9940003544978278650367 : Int) * 500488442450000000000 := rfl
  have hBridge11 : q11EdgeS003G018082F03AtanArgument = q11EdgeS003G018082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082F03AtanMagnitude = q11EdgeS003G018082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G018082F03AtanMagnitude = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (1 : Int) * 500488442450000000000 < (9940003544978278650367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9439515102528278650366 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 500488442450000000000 * (9940003544978278650367 : Int) = (500488442450000000000 : Int) * 1 * (9940003544978278650367 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082F03AtanMagnitude) = N3.frac (500488442450000000000) (9940003544978278650367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082F03AtanReduced = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hInt14 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500488442450000000000 : Int) * 9940003544978278650367 = (500488442450000000000 : Int) * 9940003544978278650367 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082F03AtanMagnitude) = q11EdgeS003G018082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082F03AtanIndex_exact : atIdx q11EdgeS003G018082F03AtanReduced = q11EdgeS003G018082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G018082F03AtanReduced = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9940003544978278650367 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9940003544978278650366 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (500488442450000000000 : Int) * 8 < (1 : Int) * 9940003544978278650367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5936096005378278650366 rfl
  have hBridge13 : q11EdgeS003G018082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G018082F03AtanIndex]
theorem q11EdgeS003G018082F03AtanRatio_exact : (q11EdgeS003G018082F03AtanReduced - (q11EdgeS003G018082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082F03AtanReduced * ((q11EdgeS003G018082F03AtanIndex : Rat) / 4)) = q11EdgeS003G018082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G018082F03AtanReduced = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G018082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G018082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((500488442450000000000 : Int) * 1 - (0 : Int) * 9940003544978278650367) * (9940003544978278650367 : Int) = (500488442450000000000 : Int) * 9940003544978278650367 * 1 := rfl
  have hBridge16 : (q11EdgeS003G018082F03AtanReduced - ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (500488442450000000000) (9940003544978278650367) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500488442450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9940003544978278650367 * 1 := rfl
  have hBridge22 : (q11EdgeS003G018082F03AtanReduced * ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082F03AtanReduced * ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (500488442450000000000 : Int) * 1 * (9940003544978278650367 : Int) = (500488442450000000000 : Int) * 9940003544978278650367 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F03AtanReduced - ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F03AtanReduced * ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (500488442450000000000) (9940003544978278650367) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082F03AtanRatio = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hInt35 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9940003544978278650367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (500488442450000000000 : Int) * 9940003544978278650367 = (500488442450000000000 : Int) * 9940003544978278650367 := rfl
  have hBridge38 : ((q11EdgeS003G018082F03AtanReduced - ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082F03AtanReduced * ((q11EdgeS003G018082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082F03AtanDown_exact : rdn q11EdgeS003G018082F03AtanRatio = q11EdgeS003G018082F03AtanDown := by
  have hBridge1 : q11EdgeS003G018082F03AtanRatio = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hInt2 : 0 < (9940003544978278650367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55361435189 : Int) * 9940003544978278650367 ≤ (500488442450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7529177576124938435637 rfl
  have hInt4 : (500488442450000000000 : Int) * 1099511627776 < ((55361435189 : Int)+1) * 9940003544978278650367 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2410825968853340214729 rfl
  have hBridge5 : (rdn q11EdgeS003G018082F03AtanRatio) = N3.frac (55361435189) 1099511627776 := root129_rdn_cert (55361435189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55361435189 : Int) * 1099511627776 = (55361435189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082F03AtanRatio) = q11EdgeS003G018082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082F03AtanUp_exact : rup q11EdgeS003G018082F03AtanRatio = q11EdgeS003G018082F03AtanUp := by
  have hBridge1 : q11EdgeS003G018082F03AtanRatio = N3.frac (500488442450000000000) (9940003544978278650367) := rfl
  have hInt2 : 0 < (9940003544978278650367 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55361435190 : Int)-1) * 9940003544978278650367 < (500488442450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7529177576124938435636 rfl
  have hInt4 : (500488442450000000000 : Int) * 1099511627776 ≤ (55361435190 : Int) * 9940003544978278650367 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2410825968853340214730 rfl
  have hBridge5 : (rup q11EdgeS003G018082F03AtanRatio) = N3.frac (55361435190) 1099511627776 := root129_rup_cert (55361435190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082F03AtanUp = N3.frac (27680717595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55361435190 : Int) * 549755813888 = (27680717595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082F03AtanRatio) = q11EdgeS003G018082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082F03AtanH0 : Rat := ((8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G018082F03AtanH1 : Rat := ((2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G018082F03AtanH2 : Rat := ((1222212105831902905392392359787068951257391223336188168216788710622333607693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G018082F03AtanH3 : Rat := ((144403951729476025937219169811803064542328996441615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082F03AtanH4 : Rat := ((13270600019205248294576447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082F03AtanP1 : Rat := ((3064888506185847465721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082F03AtanP2 : Rat := ((9393541555350115559149583086166918270049841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082F03AtanP3 : Rat := ((28790157545371697875216039961017436293835009460504842446209000361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082F03AtanP4 : Rat := ((88238622952089468132969919266426810084686713323804355775067772890055083646992624125281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082F03AtanP5 : Rat := ((270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082F03AtanP6 : Rat := ((828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082F03AtanH6_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 6 0 = q11EdgeS003G018082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082F03AtanH5_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 5 1 = q11EdgeS003G018082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3064888506185847465721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH6)) = q11EdgeS003G018082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 5 0 q11EdgeS003G018082F03AtanH6 q11EdgeS003G018082F03AtanH5 q11EdgeS003G018082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_352ec4c8e22b1665 : q11EdgeS003G018082F03AtanH4 = N3.frac (13270600019205248294576447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanH4_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 4 2 = q11EdgeS003G018082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH4 = N3.frac (13270600019205248294576447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_352ec4c8e22b1665
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3064888506185847465721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3064888506185847465721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH5) = N3.frac (-3064888506185847465721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3064888506185847465721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270600019205248294576447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH5)) = N3.frac (13270600019205248294576447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270600019205248294576447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270600019205248294576447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH5)) = q11EdgeS003G018082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 4 1 q11EdgeS003G018082F03AtanH5 q11EdgeS003G018082F03AtanH4 q11EdgeS003G018082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87a04d63b9ba70bd : q11EdgeS003G018082F03AtanH3 = N3.frac (144403951729476025937219169811803064542328996441615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanH3_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 3 3 = q11EdgeS003G018082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH3 = N3.frac (144403951729476025937219169811803064542328996441615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87a04d63b9ba70bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH4 = N3.frac (13270600019205248294576447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_352ec4c8e22b1665
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3064888506185847465721 : Int) * (13270600019205248294576447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-40672909469051852135089803872707771944046473287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH4) = N3.frac (-40672909469051852135089803872707771944046473287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-40672909469051852135089803872707771944046473287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144403951729476025937219169811803064542328996441615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH4)) = N3.frac (144403951729476025937219169811803064542328996441615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144403951729476025937219169811803064542328996441615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144403951729476025937219169811803064542328996441615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH4)) = q11EdgeS003G018082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 3 2 q11EdgeS003G018082F03AtanH4 q11EdgeS003G018082F03AtanH3 q11EdgeS003G018082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7175db510e086614 : q11EdgeS003G018082F03AtanH2 = N3.frac (1222212105831902905392392359787068951257391223336188168216788710622333607693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanH2_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 2 4 = q11EdgeS003G018082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH2 = N3.frac (1222212105831902905392392359787068951257391223336188168216788710622333607693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7175db510e086614
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH3 = N3.frac (144403951729476025937219169811803064542328996441615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87a04d63b9ba70bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3064888506185847465721 : Int) * (144403951729476025937219169811803064542328996441615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-442582011903487001766561645554716042211023439723153952296877374690379415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH3) = N3.frac (-442582011903487001766561645554716042211023439723153952296877374690379415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-442582011903487001766561645554716042211023439723153952296877374690379415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222212105831902905392392359787068951257391223336188168216788710622333607693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH3)) = N3.frac (1222212105831902905392392359787068951257391223336188168216788710622333607693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222212105831902905392392359787068951257391223336188168216788710622333607693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222212105831902905392392359787068951257391223336188168216788710622333607693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH3)) = q11EdgeS003G018082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 2 3 q11EdgeS003G018082F03AtanH3 q11EdgeS003G018082F03AtanH2 q11EdgeS003G018082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_535c9e600ebaea71 : q11EdgeS003G018082F03AtanH1 = N3.frac (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanH1_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 1 5 = q11EdgeS003G018082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH1 = N3.frac (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_535c9e600ebaea71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH2 = N3.frac (1222212105831902905392392359787068951257391223336188168216788710622333607693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7175db510e086614
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3064888506185847465721 : Int) * (1222212105831902905392392359787068951257391223336188168216788710622333607693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3745943835285399805287534562751717181277962203726233525847688721268425802709872810390751079391653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH2) = N3.frac (-3745943835285399805287534562751717181277962203726233525847688721268425802709872810390751079391653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3745943835285399805287534562751717181277962203726233525847688721268425802709872810390751079391653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH2)) = N3.frac (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH2)) = q11EdgeS003G018082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 1 4 q11EdgeS003G018082F03AtanH2 q11EdgeS003G018082F03AtanH1 q11EdgeS003G018082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b71a14c17d3a8fdd : q11EdgeS003G018082F03AtanH0 = N3.frac (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanH0_exact : hsum (-q11EdgeS003G018082F03AtanDown ^ 2) 0 6 = q11EdgeS003G018082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge8 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (-3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082F03AtanH0 = N3.frac (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b71a14c17d3a8fdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082F03AtanH1 = N3.frac (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_535c9e600ebaea71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3064888506185847465721 : Int) * (2463319082653365745360962536063080975184845761118207715762985368313395357473929962466130459332353627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7549798343492566263944243453962594471483853666463329409590577138674121171553857439894711398954810062483994837240132520067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH1) = N3.frac (-7549798343492566263944243453962594471483853666463329409590577138674121171553857439894711398954810062483994837240132520067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7549798343492566263944243453962594471483853666463329409590577138674121171553857439894711398954810062483994837240132520067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH1)) = N3.frac (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082F03AtanDown ^ 2)) * q11EdgeS003G018082F03AtanH1)) = q11EdgeS003G018082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082F03AtanDown ^ 2) 0 5 q11EdgeS003G018082F03AtanH1 q11EdgeS003G018082F03AtanH0 q11EdgeS003G018082F03AtanH1_exact hBridge33
theorem q11EdgeS003G018082F03AtanP0_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eccf267a7346bbcf : q11EdgeS003G018082F03AtanP1 = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP1_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP1 = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eccf267a7346bbcf
  have hBridge2 : q11EdgeS003G018082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP0 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3064888506185847465721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3064888506185847465721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP0 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 0 q11EdgeS003G018082F03AtanP0 q11EdgeS003G018082F03AtanP1 q11EdgeS003G018082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1780773c01de51f3 : q11EdgeS003G018082F03AtanP2 = N3.frac (9393541555350115559149583086166918270049841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP2_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP2 = N3.frac (9393541555350115559149583086166918270049841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1780773c01de51f3
  have hBridge2 : q11EdgeS003G018082F03AtanP1 = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eccf267a7346bbcf
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3064888506185847465721 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9393541555350115559149583086166918270049841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP1 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (9393541555350115559149583086166918270049841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9393541555350115559149583086166918270049841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9393541555350115559149583086166918270049841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP1 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 1 q11EdgeS003G018082F03AtanP1 q11EdgeS003G018082F03AtanP2 q11EdgeS003G018082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_772e57270d7f66f0 : q11EdgeS003G018082F03AtanP3 = N3.frac (28790157545371697875216039961017436293835009460504842446209000361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP3_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP3 = N3.frac (28790157545371697875216039961017436293835009460504842446209000361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_772e57270d7f66f0
  have hBridge2 : q11EdgeS003G018082F03AtanP2 = N3.frac (9393541555350115559149583086166918270049841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1780773c01de51f3
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9393541555350115559149583086166918270049841 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (28790157545371697875216039961017436293835009460504842446209000361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP2 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (28790157545371697875216039961017436293835009460504842446209000361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28790157545371697875216039961017436293835009460504842446209000361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (28790157545371697875216039961017436293835009460504842446209000361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP2 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 2 q11EdgeS003G018082F03AtanP2 q11EdgeS003G018082F03AtanP3 q11EdgeS003G018082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f527770c4cf59fcc : q11EdgeS003G018082F03AtanP4 = N3.frac (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP4_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP4 = N3.frac (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f527770c4cf59fcc
  have hBridge2 : q11EdgeS003G018082F03AtanP3 = N3.frac (28790157545371697875216039961017436293835009460504842446209000361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_772e57270d7f66f0
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28790157545371697875216039961017436293835009460504842446209000361 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP3 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP3 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 3 q11EdgeS003G018082F03AtanP3 q11EdgeS003G018082F03AtanP4 q11EdgeS003G018082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3941cfd79ea0f84f : q11EdgeS003G018082F03AtanP5 = N3.frac (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP5_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP5 = N3.frac (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3941cfd79ea0f84f
  have hBridge2 : q11EdgeS003G018082F03AtanP4 = N3.frac (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f527770c4cf59fcc
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88238622952089468132969919266426810084686713323804355775067772890055083646992624125281 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP4 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP4 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 4 q11EdgeS003G018082F03AtanP4 q11EdgeS003G018082F03AtanP5 q11EdgeS003G018082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_19e6491595d94bb2 : q11EdgeS003G018082F03AtanP6 = N3.frac (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanP6_exact : (q11EdgeS003G018082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G018082F03AtanP6 = N3.frac (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19e6491595d94bb2
  have hBridge2 : q11EdgeS003G018082F03AtanP5 = N3.frac (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3941cfd79ea0f84f
  have hBridge3 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55361435189 : Int) * (55361435189 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3064888506185847465721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082F03AtanDown ^ 2) = (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanDown) := pow_two q11EdgeS003G018082F03AtanDown
  have hBridge10 : (q11EdgeS003G018082F03AtanDown ^ 2) = N3.frac (3064888506185847465721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (270441541287525724018749476457586730859592588330414217269209822484965623885172580408238290297048998256992601 : Int) * (3064888506185847465721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082F03AtanP5 * (q11EdgeS003G018082F03AtanDown ^ 2)) = N3.frac (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082F03AtanP5 * (q11EdgeS003G018082F03AtanDown ^ 2)) = q11EdgeS003G018082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082F03AtanDown ^ 2) 5 q11EdgeS003G018082F03AtanP5 q11EdgeS003G018082F03AtanP6 q11EdgeS003G018082F03AtanP5_exact hBridge19
def q11EdgeS003G018082F03AtanSeries : QI := ⟨((7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Rat) / (45045 * 2 ^ 520)), ((7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G018082F03AtanShifted : QI := ⟨((7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Rat) / (45045 * 2 ^ 520)), ((7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G018082F03AtanPositive : QI := ⟨((4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G018082F03AtanValue : QI := ⟨((1671794104357 : Rat) / 1099511627776), ((1671794104359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c33173bb29fe2021 : q11EdgeS003G018082F03AtanSeries.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21add963bd990efa : q11EdgeS003G018082F03AtanSeries.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanSeries_exact : atser q11EdgeS003G018082F03AtanRatio = q11EdgeS003G018082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082F03AtanRatio q11EdgeS003G018082F03AtanDown q11EdgeS003G018082F03AtanUp q11EdgeS003G018082F03AtanH0 q11EdgeS003G018082F03AtanP6 q11EdgeS003G018082F03AtanSeries
    q11EdgeS003G018082F03AtanDown_exact q11EdgeS003G018082F03AtanUp_exact q11EdgeS003G018082F03AtanH0_exact q11EdgeS003G018082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03AtanDown = N3.frac (55361435189) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082F03AtanUp = N3.frac (27680717595) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082F03AtanH0 = N3.frac (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b71a14c17d3a8fdd
  have hBridge7 : q11EdgeS003G018082F03AtanP6 = N3.frac (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_19e6491595d94bb2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55361435189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55361435189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (55361435189 : Int) * (8939946029227645696893815687536473550080946718486796142548644093274669889116800881951826437716722775862920496048329932027773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (494928242690244206975641715800461955516419077459268992797961965249653307841709588477194079151831093097415246590239348143644330287504097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) = N3.frac (494928242690244206975641715800461955516419077459268992797961965249653307841709588477194079151831093097415246590239348143644330287504097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55361435189 : Int) * (828873171487322907798361242087855417596918870290488851151150213502142017163815649342433313618105982318651117542967927162898130321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) = N3.frac (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat)) = N3.frac (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((494928242690244206975641715800461955516419077459268992797961965249653307841709588477194079151831093097415246590239348143644330287504097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) - ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat))) = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((494928242690244206975641715800461955516419077459268992797961965249653307841709588477194079151831093097415246590239348143644330287504097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (45887608363196309895193998584256346745294354163677996136131470587602347995888305667015072359423285437067183789757439822334457487175317265669 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7778309908781510680430270404218261805909524392438616651719632307662283926085079279015757598857078846419449812277544648222380073240545461357455007258321151183021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) + ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat))) = N3.frac (7778309908781510680430270404218261805909524392438616651719632307662283926085079279015757598857078846419449812277544648222380073240545461357455007258321151183021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27680717595 : Int) * 1099511627776 - (55361435189 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082F03AtanUp - q11EdgeS003G018082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7778309908781510680430270404218261805909524392438616651719632307662283926085079279015757598857078846419449812277544648222380073240545461357455007258321151183021 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) + ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F03AtanUp - q11EdgeS003G018082F03AtanDown)) = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082F03AtanSeries.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33173bb29fe2021
  have hBridge52 : q11EdgeS003G018082F03AtanSeries.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21add963bd990efa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) - ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat))) = q11EdgeS003G018082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanH0) + ((q11EdgeS003G018082F03AtanDown * q11EdgeS003G018082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G018082F03AtanUp - q11EdgeS003G018082F03AtanDown)) = q11EdgeS003G018082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5bb69050a296c89c : q11EdgeS003G018082F03AtanShifted.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d7800ec552c0374 : q11EdgeS003G018082F03AtanShifted.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanShifted_exact : atanS q11EdgeS003G018082F03AtanReduced = q11EdgeS003G018082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082F03AtanReduced q11EdgeS003G018082F03AtanRatio q11EdgeS003G018082F03AtanIndex q11EdgeS003G018082F03AtanSeries q11EdgeS003G018082F03AtanShifted
    q11EdgeS003G018082F03AtanIndex_exact q11EdgeS003G018082F03AtanRatio_exact q11EdgeS003G018082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03AtanSeries.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33173bb29fe2021
  have hBridge5 : q11EdgeS003G018082F03AtanSeries.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21add963bd990efa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G018082F03AtanSeries.lo) = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G018082F03AtanSeries.hi) = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G018082F03AtanShifted.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb69050a296c89c
  have hBridge17 : q11EdgeS003G018082F03AtanShifted.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d7800ec552c0374
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G018082F03AtanSeries.lo) = q11EdgeS003G018082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G018082F03AtanSeries.hi) = q11EdgeS003G018082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G018082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c7960aa825335e0f : q11EdgeS003G018082F03AtanPositive.lo = N3.frac (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46b2dc750fac3a43 : q11EdgeS003G018082F03AtanPositive.hi = N3.frac (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082F03AtanPositive_exact : atanP q11EdgeS003G018082F03AtanMagnitude = q11EdgeS003G018082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082F03AtanMagnitude q11EdgeS003G018082F03AtanReduced q11EdgeS003G018082F03AtanShifted q11EdgeS003G018082F03AtanPositive
    q11EdgeS003G018082F03AtanReduced_exact q11EdgeS003G018082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03AtanMagnitude = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (1 : Int) * 500488442450000000000 < (9940003544978278650367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9439515102528278650366 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082F03AtanShifted.lo = N3.frac (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb69050a296c89c
  have hBridge24 : q11EdgeS003G018082F03AtanShifted.hi = N3.frac (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d7800ec552c0374
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7778309908922129843879254274280845853125557568681062255055975933152734651331404148990893941215398034831944808118439052334743834568870915421928548069942992160941 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F03AtanShifted.hi) = N3.frac (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7778309908781510362429144447267834232215114203542133706829757953373770702693988106931485987351120574004998361474176569346796410221487492579664621133372500096851 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F03AtanShifted.lo) = N3.frac (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082F03AtanPositive.lo = N3.frac (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7960aa825335e0f
  have hBridge46 : q11EdgeS003G018082F03AtanPositive.hi = N3.frac (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46b2dc750fac3a43
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082F03AtanShifted.hi) = q11EdgeS003G018082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082F03AtanShifted.lo) = q11EdgeS003G018082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082F03AtanValue_exact : atanI q11EdgeS003G018082F03AtanArgument = q11EdgeS003G018082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082F03AtanArgument q11EdgeS003G018082F03AtanMagnitude q11EdgeS003G018082F03AtanPositive q11EdgeS003G018082F03AtanValue
    q11EdgeS003G018082F03AtanMagnitude_exact q11EdgeS003G018082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03AtanArgument = N3.frac (9940003544978278650367) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (0 : Int) * 500488442450000000000 ≤ (9940003544978278650367 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9940003544978278650367 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082F03AtanPositive.lo = N3.frac (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c7960aa825335e0f
  have hBridge10 : q11EdgeS003G018082F03AtanPositive.hi = N3.frac (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46b2dc750fac3a43
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671794104357 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1577694402429342029827832628527156163692589263609898617424381338343560340657630367060454703271587401211147469962790492612193312817627125121884498031698130880112748749737951232 rfl
  have hInt13 : (4483915107988353928462106728459263509189735638701129454967144326716955707537314854657484473437083678434238273369918995111623025202372922922402647018290299311467121733294436807 : Int) * 1099511627776 < ((1671794104357 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1371303196224292180867049969344827912539383555670298451421115855174246596523340939433883322904819653966086343767728375360010513604561025479859172473570707519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G018082F03AtanPositive.lo) = N3.frac (1671794104357) 1099511627776 := root129_rdn_cert (1671794104357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671794104359 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1577701087608600808548725983907009894636163498649636971385808951996179459310392058897662421858399307206978296289125786848583783866427071106546891617645094585878453218101428223 rfl
  have hInt17 : (4483915107991036032233758413287344066201127138580498846254108214170346819465355360226121175700050711877624316807461920642253674868471642728462852989248791258935564512090312249 : Int) * 1099511627776 ≤ (1671794104359 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1371296511045033402146156613964974181595809320630560097459688241521627477870579247596675604318007747970255517441393081123620042555761079495196778887623743814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G018082F03AtanPositive.hi) = N3.frac (1671794104359) 1099511627776 := root129_rup_cert (1671794104359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082F03AtanValue.lo = N3.frac (1671794104357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082F03AtanValue.hi = N3.frac (1671794104359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671794104357 : Int) * 1099511627776 = (1671794104357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082F03AtanPositive.lo) = q11EdgeS003G018082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671794104359 : Int) * 1099511627776 = (1671794104359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082F03AtanPositive.hi) = q11EdgeS003G018082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082F03 : EV := ⟨⟨((2728590689879 : Rat) / 549755813888), ((5457181379765 : Rat) / 1099511627776)⟩, ⟨((3892179328483 : Rat) / 2199023255552), ((3892179328485 : Rat) / 2199023255552)⟩, ⟨((1671794104357 : Rat) / 1099511627776), ((1671794104359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082F03AtU_exact : edge q11EdgeS003G018082F03U q11EdgeS003G018082Y = q11EdgeS003G018082F03 := by
  refine q11Edge082_exact q11EdgeS003G018082F03U q11EdgeS003G018082Y q11EdgeS003G018082F03LogArgument q11EdgeS003G018082F03AtanArgument q11EdgeS003G018082F03LogValue q11EdgeS003G018082F03AtanValue q11EdgeS003G018082F03
    q11EdgeS003G018082F03LogArgument_exact q11EdgeS003G018082F03AtanArgument_exact q11EdgeS003G018082F03LogValue_exact q11EdgeS003G018082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082F03U = N3.frac (29820010634934835951101) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (29820010634934835951101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29820010634934835951101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082F03LogValue.lo = N3.frac (3892179328483) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082F03LogValue.hi = N3.frac (3892179328485) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3892179328483 : Int) * (2199023255552 : Int) = (3892179328483 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) = N3.frac (3892179328483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3892179328485 : Int) * (2199023255552 : Int) = (3892179328485 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) = N3.frac (3892179328485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082F03AtanValue.lo = N3.frac (1671794104357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082F03AtanValue.hi = N3.frac (1671794104359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3892179328483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1693156072931 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) - (1 : Rat)) = N3.frac (1693156072931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29820010634934835951101 : Int) * (1693156072931 : Int) * (11184184903966938186329085706240000 : Int) = (50489932101406922716054885505747031 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) - (1 : Rat))) = N3.frac (50489932101406922716054885505747031) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1671794104357 : Int) * (8737644456224170458069598208 : Int) = (3922095128375286041037421875 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.lo) = N3.frac (3922095128375286041037421875) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50489932101406922716054885505747031 : Int) * 8737644456224170458069598208 + (3922095128375286041037421875 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (55510213865727288848582785505747031 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.lo)) = N3.frac (55510213865727288848582785505747031) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3892179328485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1693156072933 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) - (1 : Rat)) = N3.frac (1693156072933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29820010634934835951101 : Int) * (1693156072933 : Int) * (11184184903966938186329085706240000 : Int) = (50489932101466562737324755177649233 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) - (1 : Rat))) = N3.frac (50489932101466562737324755177649233) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1671794104359 : Int) * (8737644456224170458069598208 : Int) = (3922095128379978120185390625 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.hi) = N3.frac (3922095128379978120185390625) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50489932101466562737324755177649233 : Int) * 8737644456224170458069598208 + (3922095128379978120185390625 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (55510213865792934731162055177649233 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.hi)) = N3.frac (55510213865792934731162055177649233) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5457181379758 : Int) * 11184184903966938186329085706240000 ≤ (55510213865727288848582785505747031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806400722533254690738387399213056 rfl
  have hInt80 : (55510213865727288848582785505747031 : Int) * 1099511627776 < ((5457181379758 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10377784181433683495590698307026943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.lo))) = N3.frac (5457181379758) 1099511627776 := root129_rdn_cert (5457181379758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5457181379765 : Int)-1) * 11184184903966938186329085706240000 < (55510213865792934731162055177649233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5879702510256583879223444460535807 rfl
  have hInt84 : (55510213865792934731162055177649233 : Int) * 1099511627776 ≤ (5457181379765 : Int) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5304482393710354307105641245704192 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.hi))) = N3.frac (5457181379765) 1099511627776 := root129_rup_cert (5457181379765 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082F03.g.lo = N3.frac (2728590689879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5457181379758 : Int) * 549755813888 = (2728590689879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.lo))) = q11EdgeS003G018082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082F03.g.hi = N3.frac (5457181379765) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5457181379765 : Int) * 1099511627776 = (5457181379765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082F03AtanValue.hi))) = q11EdgeS003G018082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082F03.l.lo = N3.frac (3892179328483) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3892179328483 : Int) * 2199023255552 = (3892179328483 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.lo) = q11EdgeS003G018082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082F03.l.hi = N3.frac (3892179328485) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3892179328485 : Int) * 2199023255552 = (3892179328485 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082F03LogValue.hi) = q11EdgeS003G018082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082F03.a.lo = N3.frac (1671794104357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671794104357 : Int) * 1099511627776 = (1671794104357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082F03AtanValue.lo = q11EdgeS003G018082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082F03.a.hi = N3.frac (1671794104359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671794104359 : Int) * 1099511627776 = (1671794104359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082F03AtanValue.hi = q11EdgeS003G018082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082F03_exact : edge (q11EdgeS003G018082X + frequencyEdge 3) q11EdgeS003G018082Y = q11EdgeS003G018082F03 := by
  rw [q11EdgeS003G018082F03U_exact]
  exact q11EdgeS003G018082F03AtU_exact

end Li2Lean.P0.Q11Data
end
