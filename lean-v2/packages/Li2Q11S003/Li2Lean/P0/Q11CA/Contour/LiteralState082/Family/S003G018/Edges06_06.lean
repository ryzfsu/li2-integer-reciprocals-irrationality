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
def q11EdgeS003G018082P06U : Rat := ((6933107578869768848601 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082P06LogArgument : Rat := ((50322378829415670733466853446752709259657201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082P06AtanArgument : Rat := ((2311035859623256282867 : Rat) / 500488442450000000000)
theorem q11EdgeS003G018082P06U_exact : q11EdgeS003G018082X - pinnedEdge 6 = q11EdgeS003G018082P06U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (32 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (6933107578869768848601 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 6) = N3.frac (6933107578869768848601) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P06U = N3.frac (6933107578869768848601) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6933107578869768848601 : Int) * 5085978456903348245000 = (6933107578869768848601 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 6) = q11EdgeS003G018082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P06LogArgument_exact : q11EdgeS003G018082P06U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P06LogArgument := by
  have hBridge1 : q11EdgeS003G018082P06U = N3.frac (6933107578869768848601) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6933107578869768848601 : Int) * (6933107578869768848601 : Int) * (25867176864084963361486857491744580025000000 : Int) = (48067980700181428075444353446752709259657201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082P06U * q11EdgeS003G018082P06U) = N3.frac (48067980700181428075444353446752709259657201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06U ^ 2) = (q11EdgeS003G018082P06U * q11EdgeS003G018082P06U) := pow_two q11EdgeS003G018082P06U
  have hBridge8 : (q11EdgeS003G018082P06U ^ 2) = N3.frac (48067980700181428075444353446752709259657201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((48067980700181428075444353446752709259657201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P06U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P06LogArgument = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 = (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P06U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P06AtanArgument_exact : q11EdgeS003G018082P06U / q11EdgeS003G018082Y = q11EdgeS003G018082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P06U = N3.frac (6933107578869768848601) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6933107578869768848601 : Int) * 1017195691380669649 * (500488442450000000000 : Int) = (2311035859623256282867 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P06U / q11EdgeS003G018082Y) = N3.frac (2311035859623256282867) (500488442450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P06AtanArgument = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hInt10 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2311035859623256282867 : Int) * 500488442450000000000 = (2311035859623256282867 : Int) * 500488442450000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P06U / q11EdgeS003G018082Y) = q11EdgeS003G018082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P06LogK : Int := 1
def q11EdgeS003G018082P06LogDown : Rat := ((133687860853 : Rat) / 137438953472)
def q11EdgeS003G018082P06LogUp : Rat := ((1069502886825 : Rat) / 1099511627776)
def q11EdgeS003G018082P06LogY : Rat := ((-3751092619 : Rat) / 271126814325)
theorem q11EdgeS003G018082P06LogK_exact : logRed q11EdgeS003G018082P06LogArgument = q11EdgeS003G018082P06LogK := by
  have hBridge1 : q11EdgeS003G018082P06LogArgument = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5563295585723042606812188131323888179182801 : Int) * 50322378829415670733466853446752709259657201 + (-10822915445151507733310750662346860248838463 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P06LogArgument.num = (50322378829415670733466853446752709259657201 : Int) ∧ q11EdgeS003G018082P06LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (5563295585723042606812188131323888179182801) (-10822915445151507733310750662346860248838463) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 50322378829415670733466853446752709259657201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (50322378829415670733466853446752709259657201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 50322378829415670733466853446752709259657201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51734353728169926722973714983489160050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50322378829415670733466853446752709259657201 : Int) * 1 * (51734353728169926722973714983489160050000000 : Int) = (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P06LogArgument / pow2z (1 : Int)) = N3.frac (50322378829415670733466853446752709259657201) (51734353728169926722973714983489160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51734353728169926722973714983489160050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51734353728169926722973714983489160049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (50322378829415670733466853446752709259657201 : Int) * 3 ≤ (4 : Int) * 51734353728169926722973714983489160050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55970278424432694691494299593698512421028397 rfl
  have hBridge42 : (q11EdgeS003G018082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51734353728169926722973714983489160050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51734353728169926722973714983489160049999999 rfl
  have hInt45 : (2 : Int) * 51734353728169926722973714983489160050000000 ≤ (50322378829415670733466853446752709259657201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47498429031907158754453130373279807678971603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 50322378829415670733466853446752709259657201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G018082P06LogDown_exact : rdn (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK) = q11EdgeS003G018082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogArgument = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51734353728169926722973714983489160050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50322378829415670733466853446752709259657201 : Int) * 1 * (51734353728169926722973714983489160050000000 : Int) = (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK) = N3.frac (50322378829415670733466853446752709259657201) (51734353728169926722973714983489160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51734353728169926722973714983489160050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1069502886824 : Int) * 51734353728169926722973714983489160050000000 ≤ (50322378829415670733466853446752709259657201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39641958436053576266467329837784738070014976 rfl
  have hInt18 : (50322378829415670733466853446752709259657201 : Int) * 1099511627776 < ((1069502886824 : Int)+1) * 51734353728169926722973714983489160050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12092395292116350456506385145704421979985023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK)) = N3.frac (1069502886824) 1099511627776 := root129_rdn_cert (1069502886824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P06LogDown = N3.frac (133687860853) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069502886824 : Int) * 137438953472 = (133687860853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK)) = q11EdgeS003G018082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P06LogUp_exact : rup (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK) = q11EdgeS003G018082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G018082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogArgument = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51734353728169926722973714983489160050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50322378829415670733466853446752709259657201 : Int) * 1 * (51734353728169926722973714983489160050000000 : Int) = (50322378829415670733466853446752709259657201 : Int) * 25867176864084963361486857491744580025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK) = N3.frac (50322378829415670733466853446752709259657201) (51734353728169926722973714983489160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51734353728169926722973714983489160050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1069502886825 : Int)-1) * 51734353728169926722973714983489160050000000 < (50322378829415670733466853446752709259657201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39641958436053576266467329837784738070014975 rfl
  have hInt18 : (50322378829415670733466853446752709259657201 : Int) * 1099511627776 ≤ (1069502886825 : Int) * 51734353728169926722973714983489160050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12092395292116350456506385145704421979985024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK)) = N3.frac (1069502886825) 1099511627776 := root129_rup_cert (1069502886825 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P06LogUp = N3.frac (1069502886825) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1069502886825 : Int) * 1099511627776 = (1069502886825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P06LogArgument / pow2z q11EdgeS003G018082P06LogK)) = q11EdgeS003G018082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P06LogY_exact : logCoordinate q11EdgeS003G018082P06LogDown = q11EdgeS003G018082P06LogY := by
  have hBridge1 : q11EdgeS003G018082P06LogDown = N3.frac (133687860853) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((133687860853 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-3751092619 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P06LogDown - (1 : Rat)) = N3.frac (-3751092619) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((133687860853 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (271126814325 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P06LogDown + (1 : Rat)) = N3.frac (271126814325) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3751092619 : Int) * 137438953472 * (271126814325 : Int) = (-3751092619 : Int) * 137438953472 * (271126814325 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P06LogDown - (1 : Rat)) / (q11EdgeS003G018082P06LogDown + (1 : Rat))) = N3.frac (-3751092619) (271126814325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P06LogDown = ((q11EdgeS003G018082P06LogDown - (1 : Rat)) / (q11EdgeS003G018082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P06LogDown = N3.frac (-3751092619) (271126814325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt23 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3751092619 : Int) * 271126814325 = (-3751092619 : Int) * 271126814325 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P06LogDown = q11EdgeS003G018082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P06LogH0 : Rat := ((55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244 : Rat) / 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375)
def q11EdgeS003G018082P06LogH1 : Rat := ((249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229 : Rat) / 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375)
def q11EdgeS003G018082P06LogH2 : Rat := ((2039358965661631796269511213641316218607567809474655691483249501320864 : Rat) / 10195400671716766154877727711199623373053104333966111489396911865234375)
def q11EdgeS003G018082P06LogH3 : Rat := ((19816455527302733888583097655715444557891439149 : Rat) / 138694537099505116501794414438908247887312109375)
def q11EdgeS003G018082P06LogH4 : Rat := ((29953106672917782362012 : Rat) / 269535747968751092420625)
def q11EdgeS003G018082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P06LogP1 : Rat := ((14070695836316279161 : Rat) / 73509749446023025205625)
def q11EdgeS003G018082P06LogP2 : Rat := ((197984481318128274643492579699682863921 : Rat) / 5403683263617082461108873289827594073531640625)
def q11EdgeS003G018082P06LogP3 : Rat := ((2785779416938225670982373210471847211110910661123011050281 : Rat) / 397223402794159720319911469267517793755315753271406941145334228515625)
def q11EdgeS003G018082P06LogP4 : Rat := ((39197854842808283794640275966031139193403415823681907370816794582692603494241 : Rat) / 29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625)
def q11EdgeS003G018082P06LogP5 : Rat := ((551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801 : Rat) / 2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625)
def q11EdgeS003G018082P06LogP6 : Rat := ((7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961 : Rat) / 157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625)
theorem q11EdgeS003G018082P06LogH6_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 6 0 = q11EdgeS003G018082P06LogH6 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P06LogH5_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 5 1 = q11EdgeS003G018082P06LogH5 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 73509749446023025205625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH6)) = q11EdgeS003G018082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 5 0 q11EdgeS003G018082P06LogH6 q11EdgeS003G018082P06LogH5 q11EdgeS003G018082P06LogH6_exact hBridge32
theorem q11EdgeS003G018082P06LogH4_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 4 2 = q11EdgeS003G018082P06LogH4 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH4 = N3.frac (29953106672917782362012) (269535747968751092420625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (808607243906253277261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (1 : Int) * (808607243906253277261875 : Int) = (14070695836316279161 : Int) * 73509749446023025205625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH5) = N3.frac (14070695836316279161) (808607243906253277261875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (808607243906253277261875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269535747968751092420625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 808607243906253277261875 + (14070695836316279161 : Int) * 9) * (269535747968751092420625 : Int) = (29953106672917782362012 : Int) * 9 * 808607243906253277261875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH5)) = N3.frac (29953106672917782362012) (269535747968751092420625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269535747968751092420625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269535747968751092420625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29953106672917782362012 : Int) * 269535747968751092420625 = (29953106672917782362012 : Int) * 269535747968751092420625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH5)) = q11EdgeS003G018082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 4 1 q11EdgeS003G018082P06LogH5 q11EdgeS003G018082P06LogH4 q11EdgeS003G018082P06LogH5_exact hBridge32
theorem q11EdgeS003G018082P06LogH3_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 3 3 = q11EdgeS003G018082P06LogH3 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH3 = N3.frac (19816455527302733888583097655715444557891439149) (138694537099505116501794414438908247887312109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH4 = N3.frac (29953106672917782362012) (269535747968751092420625) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269535747968751092420625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19813505299929302357399202062701178269616015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (29953106672917782362012 : Int) * (19813505299929302357399202062701178269616015625 : Int) = (421461053347361597699370430609469753631932 : Int) * 73509749446023025205625 * 269535747968751092420625 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH4) = N3.frac (421461053347361597699370430609469753631932) (19813505299929302357399202062701178269616015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19813505299929302357399202062701178269616015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138694537099505116501794414438908247887312109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19813505299929302357399202062701178269616015625 + (421461053347361597699370430609469753631932 : Int) * 7) * (138694537099505116501794414438908247887312109375 : Int) = (19816455527302733888583097655715444557891439149 : Int) * 7 * 19813505299929302357399202062701178269616015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH4)) = N3.frac (19816455527302733888583097655715444557891439149) (138694537099505116501794414438908247887312109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138694537099505116501794414438908247887312109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138694537099505116501794414438908247887312109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19816455527302733888583097655715444557891439149 : Int) * 138694537099505116501794414438908247887312109375 = (19816455527302733888583097655715444557891439149 : Int) * 138694537099505116501794414438908247887312109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH4)) = q11EdgeS003G018082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 3 2 q11EdgeS003G018082P06LogH4 q11EdgeS003G018082P06LogH3 q11EdgeS003G018082P06LogH4_exact hBridge32
theorem q11EdgeS003G018082P06LogH2_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 2 4 = q11EdgeS003G018082P06LogH2 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH2 = N3.frac (2039358965661631796269511213641316218607567809474655691483249501320864) (10195400671716766154877727711199623373053104333966111489396911865234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH3 = N3.frac (19816455527302733888583097655715444557891439149) (138694537099505116501794414438908247887312109375) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138694537099505116501794414438908247887312109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (19816455527302733888583097655715444557891439149 : Int) * (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) = (278831318278565293965671401391543996946942681433393603867128273989 : Int) * 73509749446023025205625 * 138694537099505116501794414438908247887312109375 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH3) = N3.frac (278831318278565293965671401391543996946942681433393603867128273989) (10195400671716766154877727711199623373053104333966111489396911865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10195400671716766154877727711199623373053104333966111489396911865234375 + (278831318278565293965671401391543996946942681433393603867128273989 : Int) * 5) * (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) = (2039358965661631796269511213641316218607567809474655691483249501320864 : Int) * 5 * 10195400671716766154877727711199623373053104333966111489396911865234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH3)) = N3.frac (2039358965661631796269511213641316218607567809474655691483249501320864) (10195400671716766154877727711199623373053104333966111489396911865234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2039358965661631796269511213641316218607567809474655691483249501320864 : Int) * 10195400671716766154877727711199623373053104333966111489396911865234375 = (2039358965661631796269511213641316218607567809474655691483249501320864 : Int) * 10195400671716766154877727711199623373053104333966111489396911865234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH3)) = q11EdgeS003G018082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 2 3 q11EdgeS003G018082P06LogH3 q11EdgeS003G018082P06LogH2 q11EdgeS003G018082P06LogH3_exact hBridge32
theorem q11EdgeS003G018082P06LogH1_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 1 5 = q11EdgeS003G018082P06LogH1 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH1 = N3.frac (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229) (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH2 = N3.frac (2039358965661631796269511213641316218607567809474655691483249501320864) (10195400671716766154877727711199623373053104333966111489396911865234375) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10195400671716766154877727711199623373053104333966111489396911865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (2039358965661631796269511213641316218607567809474655691483249501320864 : Int) * (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) = (28695199706889396243371900481953218451251337343419573320718311374850754582553735257715104 : Int) * 73509749446023025205625 * 10195400671716766154877727711199623373053104333966111489396911865234375 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH2) = N3.frac (28695199706889396243371900481953218451251337343419573320718311374850754582553735257715104) (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 + (28695199706889396243371900481953218451251337343419573320718311374850754582553735257715104 : Int) * 3) * (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) = (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229 : Int) * 3 * 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH2)) = N3.frac (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229) (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229 : Int) * 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 = (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229 : Int) * 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH2)) = q11EdgeS003G018082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 1 4 q11EdgeS003G018082P06LogH2 q11EdgeS003G018082P06LogH1 q11EdgeS003G018082P06LogH2_exact hBridge32
theorem q11EdgeS003G018082P06LogH0_exact : hsum (q11EdgeS003G018082P06LogY ^ 2) 0 6 = q11EdgeS003G018082P06LogH0 := by
  have hBridge1 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt2 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge6 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge8 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P06LogH0 = N3.frac (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244) (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P06LogH1 = N3.frac (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229) (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375) := rfl
  have hInt19 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14070695836316279161 : Int) * (249849144826278332702686750726672440725111991199320975190588393394157671827696978326322168229 : Int) * (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) = (3515551321814297557238939891281844513812438215076314943849232035124085371872472513153340918561566154027168975869 : Int) * 73509749446023025205625 * 749461348879714329919330136478571462519982219585932666851803025248348463219343273773193359375 := rfl
  have hBridge23 : ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH1) = N3.frac (3515551321814297557238939891281844513812438215076314943849232035124085371872472513153340918561566154027168975869) (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 + (3515551321814297557238939891281844513812438215076314943849232035124085371872472513153340918561566154027168975869 : Int) * 1) * (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) = (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244 : Int) * 1 * 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH1)) = N3.frac (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244) (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244 : Int) * 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 = (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244 : Int) * 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P06LogY ^ 2) * q11EdgeS003G018082P06LogH1)) = q11EdgeS003G018082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 0 5 q11EdgeS003G018082P06LogH1 q11EdgeS003G018082P06LogH0 q11EdgeS003G018082P06LogH1_exact hBridge32
theorem q11EdgeS003G018082P06LogP0_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P06LogP0 := by
  have hBridge1 : q11EdgeS003G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P06LogP1_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P06LogP1 := by
  have hBridge1 : q11EdgeS003G018082P06LogP1 = N3.frac (14070695836316279161) (73509749446023025205625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14070695836316279161 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 1 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP0 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14070695836316279161 : Int) * 73509749446023025205625 = (14070695836316279161 : Int) * 73509749446023025205625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP0 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 0 q11EdgeS003G018082P06LogP0 q11EdgeS003G018082P06LogP1 q11EdgeS003G018082P06LogP0_exact hBridge19
theorem q11EdgeS003G018082P06LogP2_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P06LogP2 := by
  have hBridge1 : q11EdgeS003G018082P06LogP2 = N3.frac (197984481318128274643492579699682863921) (5403683263617082461108873289827594073531640625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP1 = N3.frac (14070695836316279161) (73509749446023025205625) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5403683263617082461108873289827594073531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14070695836316279161 : Int) * (14070695836316279161 : Int) * (5403683263617082461108873289827594073531640625 : Int) = (197984481318128274643492579699682863921 : Int) * 73509749446023025205625 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP1 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (197984481318128274643492579699682863921) (5403683263617082461108873289827594073531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5403683263617082461108873289827594073531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5403683263617082461108873289827594073531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (197984481318128274643492579699682863921 : Int) * 5403683263617082461108873289827594073531640625 = (197984481318128274643492579699682863921 : Int) * 5403683263617082461108873289827594073531640625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP1 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 1 q11EdgeS003G018082P06LogP1 q11EdgeS003G018082P06LogP2 q11EdgeS003G018082P06LogP1_exact hBridge19
theorem q11EdgeS003G018082P06LogP3_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P06LogP3 := by
  have hBridge1 : q11EdgeS003G018082P06LogP3 = N3.frac (2785779416938225670982373210471847211110910661123011050281) (397223402794159720319911469267517793755315753271406941145334228515625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP2 = N3.frac (197984481318128274643492579699682863921) (5403683263617082461108873289827594073531640625) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (5403683263617082461108873289827594073531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (397223402794159720319911469267517793755315753271406941145334228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (197984481318128274643492579699682863921 : Int) * (14070695836316279161 : Int) * (397223402794159720319911469267517793755315753271406941145334228515625 : Int) = (2785779416938225670982373210471847211110910661123011050281 : Int) * 5403683263617082461108873289827594073531640625 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP2 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (2785779416938225670982373210471847211110910661123011050281) (397223402794159720319911469267517793755315753271406941145334228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397223402794159720319911469267517793755315753271406941145334228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (397223402794159720319911469267517793755315753271406941145334228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2785779416938225670982373210471847211110910661123011050281 : Int) * 397223402794159720319911469267517793755315753271406941145334228515625 = (2785779416938225670982373210471847211110910661123011050281 : Int) * 397223402794159720319911469267517793755315753271406941145334228515625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP2 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 2 q11EdgeS003G018082P06LogP2 q11EdgeS003G018082P06LogP3 q11EdgeS003G018082P06LogP2_exact hBridge19
theorem q11EdgeS003G018082P06LogP4_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P06LogP4 := by
  have hBridge1 : q11EdgeS003G018082P06LogP4 = N3.frac (39197854842808283794640275966031139193403415823681907370816794582692603494241) (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP3 = N3.frac (2785779416938225670982373210471847211110910661123011050281) (397223402794159720319911469267517793755315753271406941145334228515625) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (397223402794159720319911469267517793755315753271406941145334228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2785779416938225670982373210471847211110910661123011050281 : Int) * (14070695836316279161 : Int) * (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 : Int) = (39197854842808283794640275966031139193403415823681907370816794582692603494241 : Int) * 397223402794159720319911469267517793755315753271406941145334228515625 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP3 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (39197854842808283794640275966031139193403415823681907370816794582692603494241) (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39197854842808283794640275966031139193403415823681907370816794582692603494241 : Int) * 29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 = (39197854842808283794640275966031139193403415823681907370816794582692603494241 : Int) * 29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP3 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 3 q11EdgeS003G018082P06LogP3 q11EdgeS003G018082P06LogP4 q11EdgeS003G018082P06LogP3_exact hBridge19
theorem q11EdgeS003G018082P06LogP5_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P06LogP5 := by
  have hBridge1 : q11EdgeS003G018082P06LogP5 = N3.frac (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801) (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP4 = N3.frac (39197854842808283794640275966031139193403415823681907370816794582692603494241) (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39197854842808283794640275966031139193403415823681907370816794582692603494241 : Int) * (14070695836316279161 : Int) * (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 : Int) = (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801 : Int) * 29199792813495363503350524797866420617661644918932441565654663321364225839714673004150390625 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP4 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801) (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801 : Int) * 2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 = (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801 : Int) * 2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP4 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 4 q11EdgeS003G018082P06LogP4 q11EdgeS003G018082P06LogP5 q11EdgeS003G018082P06LogP4_exact hBridge19
theorem q11EdgeS003G018082P06LogP6_exact : (q11EdgeS003G018082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P06LogP6 := by
  have hBridge1 : q11EdgeS003G018082P06LogP6 = N3.frac (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961) (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625) := rfl
  have hBridge2 : q11EdgeS003G018082P06LogP5 = N3.frac (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801) (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625) := rfl
  have hBridge3 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hInt4 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge8 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge10 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge9.trans hBridge8
  have hInt11 : (2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (551541092929232417978234401035543950474302634902421373322337817047681825329739250434540211811801 : Int) * (14070695836316279161 : Int) * (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 : Int) = (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961 : Int) * 2146469453595827909847727987423419141191078616290947160173244415637502915945899125420393701584027542972564697265625 * 73509749446023025205625 := rfl
  have hBridge15 : (q11EdgeS003G018082P06LogP5 * (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961) (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961 : Int) * 157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 = (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961 : Int) * 157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 := rfl
  have hBridge19 : (q11EdgeS003G018082P06LogP5 * (q11EdgeS003G018082P06LogY ^ 2)) = q11EdgeS003G018082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06LogY ^ 2) 5 q11EdgeS003G018082P06LogP5 q11EdgeS003G018082P06LogP6 q11EdgeS003G018082P06LogP5_exact hBridge19
def q11EdgeS003G018082P06LogPositive : QI := ⟨((731697525623 : Rat) / 1099511627776), ((731697525625 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P06LogPositive_exact : logPos q11EdgeS003G018082P06LogArgument q11EdgeS003G018082P06LogK = q11EdgeS003G018082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P06LogArgument q11EdgeS003G018082P06LogK q11EdgeS003G018082P06LogDown q11EdgeS003G018082P06LogUp q11EdgeS003G018082P06LogY q11EdgeS003G018082P06LogH0 q11EdgeS003G018082P06LogP6 q11EdgeS003G018082P06LogPositive
    q11EdgeS003G018082P06LogDown_exact q11EdgeS003G018082P06LogUp_exact q11EdgeS003G018082P06LogY_exact q11EdgeS003G018082P06LogH0_exact q11EdgeS003G018082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06LogDown = N3.frac (133687860853) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G018082P06LogUp = N3.frac (1069502886825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P06LogY = N3.frac (-3751092619) (271126814325) := rfl
  have hBridge7 : q11EdgeS003G018082P06LogH0 = N3.frac (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244) (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375) := rfl
  have hBridge8 : q11EdgeS003G018082P06LogP6 = N3.frac (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961) (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (133687860853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133687860852 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (271126814325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271126814324 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3751092619 : Int) * 1 < (0 : Int) * 271126814325 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3751092618 rfl
  have hBridge16 : q11EdgeS003G018082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082P06LogY) = N3.frac (3751092619) (271126814325) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3751092619) (271126814325))
  have hInt18 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3751092619 : Int) * (55096231526948063983648923950425706468418163589682720092723789233397698927983283358303258348241935169116521065460244 : Int) * (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) = (-206671067415449982405405215317734189441543930046793395891659201399109776740342306760716884753740454639149498919605937106339036 : Int) * 271126814325 * 55092715975626249686091685010534424623904351151467643777779940001362574842611410885790105007323373602962493896484375 := rfl
  have hBridge22 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0) = N3.frac (-206671067415449982405405215317734189441543930046793395891659201399109776740342306760716884753740454639149498919605937106339036) (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-206671067415449982405405215317734189441543930046793395891659201399109776740342306760716884753740454639149498919605937106339036 : Int) * (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) = (-413342134830899964810810430635468378883087860093586791783318402798219553480684613521433769507480909278298997839211874212678072 : Int) * 1 * 14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) = N3.frac (-413342134830899964810810430635468378883087860093586791783318402798219553480684613521433769507480909278298997839211874212678072) (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42780132577951275628378858912354620678522626421850790178016419571379429793693595132470458923638724128122252025435671496479536568422615528106689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3751092619 : Int) * (7760566959836680580451234986814939644554619681759966673351047356941003260454453702765284627391071609973234710178961 : Int) * (42780132577951275628378858912354620678522626421850790178016419571379429793693595132470458923638724128122252025435671496479536568422615528106689453125 : Int) = (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 271126814325 * 157786431727371256304377185701123738080946178733702385074916066479620522475570879270944861840856670229023656070413541884481906890869140625 := rfl
  have hBridge32 : ((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) = N3.frac (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859) (42780132577951275628378858912354620678522626421850790178016419571379429793693595132470458923638724128122252025435671496479536568422615528106689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (271126814325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3751092619 : Int) * (-3751092619 : Int) * (73509749446023025205625 : Int) = (14070695836316279161 : Int) * 271126814325 * 271126814325 := rfl
  have hBridge37 : (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) = N3.frac (14070695836316279161) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082P06LogY ^ 2) = (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogY) := pow_two q11EdgeS003G018082P06LogY
  have hBridge39 : (q11EdgeS003G018082P06LogY ^ 2) = N3.frac (14070695836316279161) (73509749446023025205625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 73509749446023025205625 - (14070695836316279161 : Int) * 1) * (73509749446023025205625 : Int) = (73495678750186708926464 : Int) * 1 * 73509749446023025205625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2)) = N3.frac (73495678750186708926464) (73509749446023025205625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (42780132577951275628378858912354620678522626421850790178016419571379429793693595132470458923638724128122252025435671496479536568422615528106689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73509749446023025205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (42771943919468857096448756334231107129587125290499584259958860653179871558095207111669051243528102211025212289887940539948728320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (73495678750186708926464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 73509749446023025205625 * (42771943919468857096448756334231107129587125290499584259958860653179871558095207111669051243528102211025212289887940539948728320000000000000000000000 : Int) = (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 42780132577951275628378858912354620678522626421850790178016419571379429793693595132470458923638724128122252025435671496479536568422615528106689453125 * (73495678750186708926464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))) = N3.frac (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859) (42771943919468857096448756334231107129587125290499584259958860653179871558095207111669051243528102211025212289887940539948728320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (42771943919468857096448756334231107129587125290499584259958860653179871558095207111669051243528102211025212289887940539948728320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * (21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 : Int) = (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 1 * 42771943919468857096448756334231107129587125290499584259958860653179871558095207111669051243528102211025212289887940539948728320000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2)))) = N3.frac (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859) (21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G018082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G018082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1069502886825 : Int) * 137438953472 - (133687860853 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1069502886824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (133687860853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1069502886824 : Int) = (1 : Int) * 1099511627776 * (133687860853 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) / q11EdgeS003G018082P06LogDown) = N3.frac (1) (1069502886824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-413342134830899964810810430635468378883087860093586791783318402798219553480684613521433769507480909278298997839211874212678072 : Int) * 21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 - (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875) * (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Int) = (-9113658226634455216013921266845314635848491488995910389431274204734266864777176051269189115740644363142772670285246461500406052611475324746019297651 : Int) * 14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 * 21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) = N3.frac (-9113658226634455216013921266845314635848491488995910389431274204734266864777176051269189115740644363142772670285246461500406052611475324746019297651) (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9113658226634455216013921266845314635848491488995910389431274204734266864777176051269189115740644363142772670285246461500406052611475324746019297651 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000) * (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Int) = (219170184751694642486652112495697225649226073867077049706095018899987504739737288367260117704376573261874509495433271296563247007681747404381124241037 : Int) * 329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogK : Rat) * L2.lo)) = N3.frac (219170184751694642486652112495697225649226073867077049706095018899987504739737288367260117704376573261874509495433271296563247007681747404381124241037) (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-413342134830899964810810430635468378883087860093586791783318402798219553480684613521433769507480909278298997839211874212678072 : Int) * 21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 + (29110605442298641970791263248476082419619317430601939918093097736540855748745635870120079055240813942671047508906904776188859 : Int) * 14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875) * (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) = (-45568291133172276080065123300988459188378955590439286630463749648787021625138493919294518286917914987789864859251725222154858921741004960394563403969 : Int) * 14937112574983579424237069816777552614026022971203567805783383353459071076356620097357897581242817080083018352611064910888671875 * 21385971959734428548224378167115553564793562645249792129979430326589935779047603555834525621764051105512606144943970269974364160000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) = N3.frac (-45568291133172276080065123300988459188378955590439286630463749648787021625138493919294518286917914987789864859251725222154858921741004960394563403969) (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1069502886824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-45568291133172276080065123300988459188378955590439286630463749648787021625138493919294518286917914987789864859251725222154858921741004960394563403969 : Int) * 1069502886824 + (1 : Int) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000) * (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) = (-45568291131632570239915727588249657797644676376419420721161411885162426957218393469354729435287950840939735201798922579208483241741004960394563403969 : Int) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 * 1069502886824 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) / q11EdgeS003G018082P06LogDown)) = N3.frac (-45568291131632570239915727588249657797644676376419420721161411885162426957218393469354729435287950840939735201798922579208483241741004960394563403969) (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-45568291131632570239915727588249657797644676376419420721161411885162426957218393469354729435287950840939735201798922579208483241741004960394563403969 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000) * (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Int) = (1095850923760012918275061161065362594625941427522813277380959157962130665059362344758439229720284802757945934099669498146234252732885794396029180329791 : Int) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) / q11EdgeS003G018082P06LogDown)) + ((q11EdgeS003G018082P06LogK : Rat) * L2.hi)) = N3.frac (1095850923760012918275061161065362594625941427522813277380959157962130665059362344758439229720284802757945934099669498146234252732885794396029180329791) (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (731697525623 : Int) * 329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 ≤ (219170184751694642486652112495697225649226073867077049706095018899987504739737288367260117704376573261874509495433271296563247007681747404381124241037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202090758126320182444498600276290239558524259140057914314811271733492275578008999251664856808749042504826308558543520225233040883152828151484448243712 rfl
  have hInt115 : (219170184751694642486652112495697225649226073867077049706095018899987504739737288367260117704376573261874509495433271296563247007681747404381124241037 : Int) * 1099511627776 < ((731697525623 : Int)+1) * 329343968179910199642655423773579524897820864736846798801683227029485010997333094759851694575166387024894134632137142157605208064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127253210053590017198156823497289285339296605596788884486871955295992735419324095508186837766417344520067826073593621932372167180847171848515551756287 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogK : Rat) * L2.lo))) = N3.frac (731697525623) 1099511627776 := root129_rdn_cert (731697525623 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((731697525625 : Int)-1) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 < (1095850923760012918275061161065362594625941427522813277380959157962130665059362344758439229720284802757945934099669498146234252732885794396029180329791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1056658426146442409076924783206548024287561072258878320428507315899669860402591893662794325649342115701072991650700837519779162604902855203542915874815 rfl
  have hInt119 : (1095850923760012918275061161065362594625941427522813277380959157962130665059362344758439229720284802757945934099669498146234252732885794396029180329791 : Int) * 1099511627776 ≤ (731697525625 : Int) * 1646719840899550998213277118867897624489104323684233994008416135147425054986665473799258472875831935124470673160685710788026040320000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590061414753108589136352335661349600201543251425355673579908819247755194584073580136464147226489819423397681509984873268246877715097144796457084125184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) / q11EdgeS003G018082P06LogDown)) + ((q11EdgeS003G018082P06LogK : Rat) * L2.hi))) = N3.frac (731697525625) 1099511627776 := root129_rup_cert (731697525625 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082P06LogPositive.lo = N3.frac (731697525623) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G018082P06LogPositive.hi = N3.frac (731697525625) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (731697525623 : Int) * 1099511627776 = (731697525623 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogK : Rat) * L2.lo))) = q11EdgeS003G018082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (731697525625 : Int) * 1099511627776 = (731697525625 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082P06LogY * q11EdgeS003G018082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P06LogY) * q11EdgeS003G018082P06LogP6) / ((1 : Rat) - (q11EdgeS003G018082P06LogY ^ 2))))) + ((q11EdgeS003G018082P06LogUp - q11EdgeS003G018082P06LogDown) / q11EdgeS003G018082P06LogDown)) + ((q11EdgeS003G018082P06LogK : Rat) * L2.hi))) = q11EdgeS003G018082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082P06LogValue : QI := ⟨((731697525623 : Rat) / 1099511627776), ((731697525625 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P06LogValue_exact : logI q11EdgeS003G018082P06LogArgument = q11EdgeS003G018082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P06LogArgument q11EdgeS003G018082P06LogK q11EdgeS003G018082P06LogPositive q11EdgeS003G018082P06LogValue q11EdgeS003G018082P06LogK_exact q11EdgeS003G018082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06LogArgument = N3.frac (50322378829415670733466853446752709259657201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (50322378829415670733466853446752709259657201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50322378829415670733466853446752709259657200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P06LogPositive.lo = N3.frac (731697525623) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082P06LogPositive.hi = N3.frac (731697525625) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P06LogValue.lo = N3.frac (731697525623) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082P06LogValue.hi = N3.frac (731697525625) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (731697525623 : Int) * 1099511627776 = (731697525623 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082P06LogPositive.lo = q11EdgeS003G018082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (731697525625 : Int) * 1099511627776 = (731697525625 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P06LogPositive.hi = q11EdgeS003G018082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P06AtanMagnitude : Rat := ((2311035859623256282867 : Rat) / 500488442450000000000)
def q11EdgeS003G018082P06AtanReduced : Rat := ((500488442450000000000 : Rat) / 2311035859623256282867)
def q11EdgeS003G018082P06AtanRatio : Rat := ((-309082089823256282867 : Rat) / 9744631880943025131468)
def q11EdgeS003G018082P06AtanDown : Rat := ((-4359314901 : Rat) / 137438953472)
def q11EdgeS003G018082P06AtanUp : Rat := ((-34874519207 : Rat) / 1099511627776)
def q11EdgeS003G018082P06AtanIndex : Nat := 1
theorem q11EdgeS003G018082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P06AtanArgument = q11EdgeS003G018082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P06AtanArgument = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (0 : Int) * 500488442450000000000 ≤ (2311035859623256282867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311035859623256282867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P06AtanMagnitude = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2311035859623256282867 : Int) * 500488442450000000000 = (2311035859623256282867 : Int) * 500488442450000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P06AtanArgument = q11EdgeS003G018082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P06AtanMagnitude = q11EdgeS003G018082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P06AtanMagnitude = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (1 : Int) * 500488442450000000000 < (2311035859623256282867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810547417173256282866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 500488442450000000000 * (2311035859623256282867 : Int) = (500488442450000000000 : Int) * 1 * (2311035859623256282867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P06AtanMagnitude) = N3.frac (500488442450000000000) (2311035859623256282867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P06AtanReduced = N3.frac (500488442450000000000) (2311035859623256282867) := rfl
  have hInt14 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500488442450000000000 : Int) * 2311035859623256282867 = (500488442450000000000 : Int) * 2311035859623256282867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P06AtanMagnitude) = q11EdgeS003G018082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P06AtanIndex_exact : atIdx q11EdgeS003G018082P06AtanReduced = q11EdgeS003G018082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P06AtanReduced = N3.frac (500488442450000000000) (2311035859623256282867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2311035859623256282867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2311035859623256282866 rfl
  have hInt12 : (1 : Int) * 2311035859623256282867 ≤ (500488442450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1692871679976743717133 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2311035859623256282867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2311035859623256282866 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (500488442450000000000 : Int) * 8 < (3 : Int) * 2311035859623256282867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2929200039269768848600 rfl
  have hBridge25 : q11EdgeS003G018082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P06AtanIndex]
theorem q11EdgeS003G018082P06AtanRatio_exact : (q11EdgeS003G018082P06AtanReduced - (q11EdgeS003G018082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P06AtanReduced * ((q11EdgeS003G018082P06AtanIndex : Rat) / 4)) = q11EdgeS003G018082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P06AtanReduced = N3.frac (500488442450000000000) (2311035859623256282867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9244143438493025131468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((500488442450000000000 : Int) * 4 - (1 : Int) * 2311035859623256282867) * (9244143438493025131468 : Int) = (-309082089823256282867 : Int) * 2311035859623256282867 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P06AtanReduced - ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-309082089823256282867) (9244143438493025131468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500488442450000000000 : Int) * (1 : Int) * (2311035859623256282867 : Int) = (125122110612500000000 : Int) * 2311035859623256282867 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P06AtanReduced * ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (125122110612500000000) (2311035859623256282867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2311035859623256282867 + (125122110612500000000 : Int) * 1) * (2311035859623256282867 : Int) = (2436157970235756282867 : Int) * 1 * 2311035859623256282867 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P06AtanReduced * ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2436157970235756282867) (2311035859623256282867) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9244143438493025131468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2311035859623256282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9744631880943025131468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2436157970235756282867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-309082089823256282867 : Int) * 2311035859623256282867 * (9744631880943025131468 : Int) = (-309082089823256282867 : Int) * 9244143438493025131468 * (2436157970235756282867 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P06AtanReduced - ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P06AtanReduced * ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-309082089823256282867) (9744631880943025131468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P06AtanRatio = N3.frac (-309082089823256282867) (9744631880943025131468) := rfl
  have hInt35 : (9744631880943025131468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9744631880943025131468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-309082089823256282867 : Int) * 9744631880943025131468 = (-309082089823256282867 : Int) * 9744631880943025131468 := rfl
  have hBridge38 : ((q11EdgeS003G018082P06AtanReduced - ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P06AtanReduced * ((q11EdgeS003G018082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P06AtanDown_exact : rdn q11EdgeS003G018082P06AtanRatio = q11EdgeS003G018082P06AtanDown := by
  have hBridge1 : q11EdgeS003G018082P06AtanRatio = N3.frac (-309082089823256282867) (9744631880943025131468) := rfl
  have hInt2 : 0 < (9744631880943025131468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-34874519208 : Int) * 9744631880943025131468 ≤ (-309082089823256282867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8860339385093221123552 rfl
  have hInt4 : (-309082089823256282867 : Int) * 1099511627776 < ((-34874519208 : Int)+1) * 9744631880943025131468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884292495849804007915 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P06AtanRatio) = N3.frac (-34874519208) 1099511627776 := root129_rdn_cert (-34874519208 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34874519208 : Int) * 137438953472 = (-4359314901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P06AtanRatio) = q11EdgeS003G018082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P06AtanUp_exact : rup q11EdgeS003G018082P06AtanRatio = q11EdgeS003G018082P06AtanUp := by
  have hBridge1 : q11EdgeS003G018082P06AtanRatio = N3.frac (-309082089823256282867) (9744631880943025131468) := rfl
  have hInt2 : 0 < (9744631880943025131468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-34874519207 : Int)-1) * 9744631880943025131468 < (-309082089823256282867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8860339385093221123551 rfl
  have hInt4 : (-309082089823256282867 : Int) * 1099511627776 ≤ (-34874519207 : Int) * 9744631880943025131468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 884292495849804007916 rfl
  have hBridge5 : (rup q11EdgeS003G018082P06AtanRatio) = N3.frac (-34874519207) 1099511627776 := root129_rup_cert (-34874519207 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P06AtanUp = N3.frac (-34874519207) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-34874519207 : Int) * 1099511627776 = (-34874519207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P06AtanRatio) = q11EdgeS003G018082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P06AtanH0 : Rat := ((925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G018082P06AtanH1 : Rat := ((48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G018082P06AtanH2 : Rat := ((518606325292944190725046715752232588365773057060956947924026738630053 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G018082P06AtanH3 : Rat := ((3921862509214432419650489843586322939727827671 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G018082P06AtanH4 : Rat := ((207613092608609663644415 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G018082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P06AtanP1 : Rat := ((19003626406080639801 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G018082P06AtanP2 : Rat := ((361137816581885374139322873189505319601 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G018082P06AtanP3 : Rat := ((6862928147429823638921963412679278276415782928267066039401 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G018082P06AtanP4 : Rat := ((130420522565531482696626472922265570846844877367813811735101333503077154799201 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G018082P06AtanP5 : Rat := ((2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G018082P06AtanP6 : Rat := ((47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G018082P06AtanH6_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 6 0 = q11EdgeS003G018082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P06AtanH5_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 5 1 = q11EdgeS003G018082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-19003626406080639801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH6)) = q11EdgeS003G018082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 5 0 q11EdgeS003G018082P06AtanH6 q11EdgeS003G018082P06AtanH5 q11EdgeS003G018082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_489ac1a740508091 : q11EdgeS003G018082P06AtanH4 = N3.frac (207613092608609663644415) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanH4_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 4 2 = q11EdgeS003G018082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH4 = N3.frac (207613092608609663644415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_489ac1a740508091
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19003626406080639801 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-19003626406080639801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH5) = N3.frac (-19003626406080639801) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-19003626406080639801 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207613092608609663644415 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH5)) = N3.frac (207613092608609663644415) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207613092608609663644415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207613092608609663644415 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH5)) = q11EdgeS003G018082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 4 1 q11EdgeS003G018082P06AtanH5 q11EdgeS003G018082P06AtanH4 q11EdgeS003G018082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4da931d0908a654a : q11EdgeS003G018082P06AtanH3 = N3.frac (3921862509214432419650489843586322939727827671) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanH3_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 3 3 = q11EdgeS003G018082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH3 = N3.frac (3921862509214432419650489843586322939727827671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4da931d0908a654a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH4 = N3.frac (207613092608609663644415) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_489ac1a740508091
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-19003626406080639801 : Int) * (207613092608609663644415 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-438377960993893322828081771398383617817935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH4) = N3.frac (-438377960993893322828081771398383617817935) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-438377960993893322828081771398383617817935 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3921862509214432419650489843586322939727827671 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH4)) = N3.frac (3921862509214432419650489843586322939727827671) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3921862509214432419650489843586322939727827671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3921862509214432419650489843586322939727827671 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH4)) = q11EdgeS003G018082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 3 2 q11EdgeS003G018082P06AtanH4 q11EdgeS003G018082P06AtanH3 q11EdgeS003G018082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_481df2b68930b5e8 : q11EdgeS003G018082P06AtanH2 = N3.frac (518606325292944190725046715752232588365773057060956947924026738630053) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanH2_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 2 4 = q11EdgeS003G018082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH2 = N3.frac (518606325292944190725046715752232588365773057060956947924026738630053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_481df2b68930b5e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH3 = N3.frac (3921862509214432419650489843586322939727827671) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4da931d0908a654a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-19003626406080639801 : Int) * (3921862509214432419650489843586322939727827671 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-74529609941125064458664934579060420348394614589814467443551733471 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH3) = N3.frac (-74529609941125064458664934579060420348394614589814467443551733471) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-74529609941125064458664934579060420348394614589814467443551733471 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518606325292944190725046715752232588365773057060956947924026738630053 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH3)) = N3.frac (518606325292944190725046715752232588365773057060956947924026738630053) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518606325292944190725046715752232588365773057060956947924026738630053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518606325292944190725046715752232588365773057060956947924026738630053 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH3)) = q11EdgeS003G018082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 2 3 q11EdgeS003G018082P06AtanH3 q11EdgeS003G018082P06AtanH2 q11EdgeS003G018082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c0cd3baffb09955 : q11EdgeS003G018082P06AtanH1 = N3.frac (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanH1_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 1 5 = q11EdgeS003G018082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH1 = N3.frac (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c0cd3baffb09955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH2 = N3.frac (518606325292944190725046715752232588365773057060956947924026738630053) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_481df2b68930b5e8
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19003626406080639801 : Int) * (518606325292944190725046715752232588365773057060956947924026738630053 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-9855400857697440219215762339296877182595496854998477061730758625230296335301324486539453 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH2) = N3.frac (-9855400857697440219215762339296877182595496854998477061730758625230296335301324486539453) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-9855400857697440219215762339296877182595496854998477061730758625230296335301324486539453 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH2)) = N3.frac (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH2)) = q11EdgeS003G018082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 1 4 q11EdgeS003G018082P06AtanH2 q11EdgeS003G018082P06AtanH1 q11EdgeS003G018082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_458489ad404ef38a : q11EdgeS003G018082P06AtanH0 = N3.frac (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanH0_exact : hsum (-q11EdgeS003G018082P06AtanDown ^ 2) 0 6 = q11EdgeS003G018082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge8 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (-19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P06AtanH0 = N3.frac (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_458489ad404ef38a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P06AtanH1 = N3.frac (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7c0cd3baffb09955
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-19003626406080639801 : Int) * (48986611977975479130176827090332771368753171732021595599746937286714109136549385519078381001 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-310307757643026992086766140587693704580591460443284367762731117045430768677751956026031854083087691584440940267 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH1) = N3.frac (-310307757643026992086766140587693704580591460443284367762731117045430768677751956026031854083087691584440940267) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-310307757643026992086766140587693704580591460443284367762731117045430768677751956026031854083087691584440940267 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH1)) = N3.frac (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P06AtanDown ^ 2)) * q11EdgeS003G018082P06AtanH1)) = q11EdgeS003G018082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P06AtanDown ^ 2) 0 5 q11EdgeS003G018082P06AtanH1 q11EdgeS003G018082P06AtanH0 q11EdgeS003G018082P06AtanH1_exact hBridge33
theorem q11EdgeS003G018082P06AtanP0_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64ed63974bba918c : q11EdgeS003G018082P06AtanP1 = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP1_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP1 = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64ed63974bba918c
  have hBridge2 : q11EdgeS003G018082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP0 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19003626406080639801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (19003626406080639801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP0 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 0 q11EdgeS003G018082P06AtanP0 q11EdgeS003G018082P06AtanP1 q11EdgeS003G018082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_306b91536e085b19 : q11EdgeS003G018082P06AtanP2 = N3.frac (361137816581885374139322873189505319601) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP2_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP2 = N3.frac (361137816581885374139322873189505319601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_306b91536e085b19
  have hBridge2 : q11EdgeS003G018082P06AtanP1 = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_64ed63974bba918c
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19003626406080639801 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (361137816581885374139322873189505319601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP1 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (361137816581885374139322873189505319601) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361137816581885374139322873189505319601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (361137816581885374139322873189505319601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP1 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 1 q11EdgeS003G018082P06AtanP1 q11EdgeS003G018082P06AtanP2 q11EdgeS003G018082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c4c19d1344f6e49a : q11EdgeS003G018082P06AtanP3 = N3.frac (6862928147429823638921963412679278276415782928267066039401) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP3_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP3 = N3.frac (6862928147429823638921963412679278276415782928267066039401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c4c19d1344f6e49a
  have hBridge2 : q11EdgeS003G018082P06AtanP2 = N3.frac (361137816581885374139322873189505319601) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_306b91536e085b19
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361137816581885374139322873189505319601 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (6862928147429823638921963412679278276415782928267066039401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP2 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (6862928147429823638921963412679278276415782928267066039401) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6862928147429823638921963412679278276415782928267066039401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (6862928147429823638921963412679278276415782928267066039401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP2 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 2 q11EdgeS003G018082P06AtanP2 q11EdgeS003G018082P06AtanP3 q11EdgeS003G018082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1544fcac4199314e : q11EdgeS003G018082P06AtanP4 = N3.frac (130420522565531482696626472922265570846844877367813811735101333503077154799201) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP4_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP4 = N3.frac (130420522565531482696626472922265570846844877367813811735101333503077154799201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1544fcac4199314e
  have hBridge2 : q11EdgeS003G018082P06AtanP3 = N3.frac (6862928147429823638921963412679278276415782928267066039401) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c4c19d1344f6e49a
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6862928147429823638921963412679278276415782928267066039401 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (130420522565531482696626472922265570846844877367813811735101333503077154799201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP3 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (130420522565531482696626472922265570846844877367813811735101333503077154799201) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130420522565531482696626472922265570846844877367813811735101333503077154799201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (130420522565531482696626472922265570846844877367813811735101333503077154799201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP3 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 3 q11EdgeS003G018082P06AtanP3 q11EdgeS003G018082P06AtanP4 q11EdgeS003G018082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91c27a5c1d788447 : q11EdgeS003G018082P06AtanP5 = N3.frac (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP5_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP5 = N3.frac (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91c27a5c1d788447
  have hBridge2 : q11EdgeS003G018082P06AtanP4 = N3.frac (130420522565531482696626472922265570846844877367813811735101333503077154799201) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_1544fcac4199314e
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130420522565531482696626472922265570846844877367813811735101333503077154799201 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP4 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP4 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 4 q11EdgeS003G018082P06AtanP4 q11EdgeS003G018082P06AtanP5 q11EdgeS003G018082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66a42f7bfcbd4b98 : q11EdgeS003G018082P06AtanP6 = N3.frac (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanP6_exact : (q11EdgeS003G018082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P06AtanP6 = N3.frac (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_66a42f7bfcbd4b98
  have hBridge2 : q11EdgeS003G018082P06AtanP5 = N3.frac (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_91c27a5c1d788447
  have hBridge3 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4359314901 : Int) * (-4359314901 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (19003626406080639801 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P06AtanDown ^ 2) = (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanDown) := pow_two q11EdgeS003G018082P06AtanDown
  have hBridge10 : (q11EdgeS003G018082P06AtanDown ^ 2) = N3.frac (19003626406080639801) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2478462886521170034983943396168100889637548477435059299569494288028259537445968525952259763599001 : Int) * (19003626406080639801 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P06AtanP5 * (q11EdgeS003G018082P06AtanDown ^ 2)) = N3.frac (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P06AtanP5 * (q11EdgeS003G018082P06AtanDown ^ 2)) = q11EdgeS003G018082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P06AtanDown ^ 2) 5 q11EdgeS003G018082P06AtanP5 q11EdgeS003G018082P06AtanP6 q11EdgeS003G018082P06AtanP5_exact hBridge19
def q11EdgeS003G018082P06AtanSeries : QI := ⟨((-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101 : Rat) / (5005 * 2 ^ 481)), ((-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G018082P06AtanShifted : QI := ⟨((635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747 : Rat) / (477313995361328125 * 2 ^ 481)), ((635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G018082P06AtanPositive : QI := ⟨((4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Rat) / (477313995361328125 * 2 ^ 481)), ((4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS003G018082P06AtanValue : QI := ⟨((1492614768679 : Rat) / 1099511627776), ((1492614768681 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09c256180ead67d0 : q11EdgeS003G018082P06AtanSeries.lo = N3.frac (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_167602636c854364 : q11EdgeS003G018082P06AtanSeries.hi = N3.frac (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanSeries_exact : atser q11EdgeS003G018082P06AtanRatio = q11EdgeS003G018082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P06AtanRatio q11EdgeS003G018082P06AtanDown q11EdgeS003G018082P06AtanUp q11EdgeS003G018082P06AtanH0 q11EdgeS003G018082P06AtanP6 q11EdgeS003G018082P06AtanSeries
    q11EdgeS003G018082P06AtanDown_exact q11EdgeS003G018082P06AtanUp_exact q11EdgeS003G018082P06AtanH0_exact q11EdgeS003G018082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06AtanDown = N3.frac (-4359314901) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G018082P06AtanUp = N3.frac (-34874519207) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P06AtanH0 = N3.frac (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_458489ad404ef38a
  have hBridge7 : q11EdgeS003G018082P06AtanP6 = N3.frac (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_66a42f7bfcbd4b98
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4359314901 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359314900 rfl
  have hBridge11 : q11EdgeS003G018082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4359314901 : Int) * (925579120075112984771062064337640535968008496621172741459879661499812655292505480795102661269128125791725603997973 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (-4034890850197908273771076930662897083626965898615286483941073902042969316924995656054260359095265810042071848011588872695673 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) = N3.frac (-4034890850197908273771076930662897083626965898615286483941073902042969316924995656054260359095265810042071848011588872695673) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P06AtanDown) = N3.frac (4359314901) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4359314901) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4359314901 : Int) * (47099782756784551108791763243337709514850467833178282926822922256380486025086788809507254889086346561657336484438801 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) = N3.frac (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat)) = N3.frac (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-4034890850197908273771076930662897083626965898615286483941073902042969316924995656054260359095265810042071848011588872695673 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) - (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat))) = N3.frac (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-4034890850197908273771076930662897083626965898615286483941073902042969316924995656054260359095265810042071848011588872695673 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (205322784805513752495152005612746166063297125211995270952493057580603995054783098275525026705599212841882942192585019821873701 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-990820132276624447860775970008048615979434612169860212470129022224798816897666086501835583384217702927676793067391962315710487230494902222874570331 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) + (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat))) = N3.frac (-990820132276624447860775970008048615979434612169860212470129022224798816897666086501835583384217702927676793067391962315710487230494902222874570331) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-34874519207 : Int) * 137438953472 - (-4359314901 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G018082P06AtanUp - q11EdgeS003G018082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-990820132276624447860775970008048615979434612169860212470129022224798816897666086501835583384217702927676793067391962315710487230494902222874570331 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) + (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P06AtanUp - q11EdgeS003G018082P06AtanDown)) = N3.frac (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P06AtanSeries.lo = N3.frac (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09c256180ead67d0
  have hBridge53 : q11EdgeS003G018082P06AtanSeries.hi = N3.frac (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_167602636c854364
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) - (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat))) = q11EdgeS003G018082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P06AtanDown * q11EdgeS003G018082P06AtanH0) + (((-q11EdgeS003G018082P06AtanDown) * q11EdgeS003G018082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P06AtanUp - q11EdgeS003G018082P06AtanDown)) = q11EdgeS003G018082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_f003b2ac61fae7d8 : q11EdgeS003G018082P06AtanShifted.lo = N3.frac (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4ffaa3f3b33b6a2 : q11EdgeS003G018082P06AtanShifted.hi = N3.frac (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanShifted_exact : atanS q11EdgeS003G018082P06AtanReduced = q11EdgeS003G018082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P06AtanReduced q11EdgeS003G018082P06AtanRatio q11EdgeS003G018082P06AtanIndex q11EdgeS003G018082P06AtanSeries q11EdgeS003G018082P06AtanShifted
    q11EdgeS003G018082P06AtanIndex_exact q11EdgeS003G018082P06AtanRatio_exact q11EdgeS003G018082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P06AtanSeries.lo = N3.frac (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_09c256180ead67d0
  have hBridge9 : q11EdgeS003G018082P06AtanSeries.hi = N3.frac (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_167602636c854364
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-990820132276624448018874514308294205400701656491674760338867808638035175531085740838900659576400688599831063630703356203960352718785367485717320101 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P06AtanSeries.lo) = N3.frac (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (-990820132248203918055311028701803571772563809869547907702628812133323360281266870587714047397908435671251897398394959029465469882390678151380692571 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P06AtanSeries.hi) = N3.frac (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P06AtanShifted.lo = N3.frac (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f003b2ac61fae7d8
  have hBridge21 : q11EdgeS003G018082P06AtanShifted.hi = N3.frac (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4ffaa3f3b33b6a2
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P06AtanSeries.lo) = q11EdgeS003G018082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P06AtanSeries.hi) = q11EdgeS003G018082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6e7fd8cd6bde2171 : q11EdgeS003G018082P06AtanPositive.lo = N3.frac (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6bc580760d43b04 : q11EdgeS003G018082P06AtanPositive.hi = N3.frac (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G018082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P06AtanPositive_exact : atanP q11EdgeS003G018082P06AtanMagnitude = q11EdgeS003G018082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P06AtanMagnitude q11EdgeS003G018082P06AtanReduced q11EdgeS003G018082P06AtanShifted q11EdgeS003G018082P06AtanPositive
    q11EdgeS003G018082P06AtanReduced_exact q11EdgeS003G018082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06AtanMagnitude = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (1 : Int) * 500488442450000000000 < (2311035859623256282867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810547417173256282866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P06AtanShifted.lo = N3.frac (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f003b2ac61fae7d8
  have hBridge24 : q11EdgeS003G018082P06AtanShifted.hi = N3.frac (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c4ffaa3f3b33b6a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (635571036373417129450044883266309297379152064146960960410051446814806500780146194191461965240134787772232856023545056694803343621129040461853166484180629428620949 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P06AtanShifted.hi) = N3.frac (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (635571036370706736495594190938445909498788845537858135047147286189266288369217544996469274735139063986509389682942229008768700638889770258767887400633099114000747 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P06AtanShifted.lo) = N3.frac (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P06AtanPositive.lo = N3.frac (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e7fd8cd6bde2171
  have hBridge46 : q11EdgeS003G018082P06AtanPositive.hi = N3.frac (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6bc580760d43b04
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P06AtanShifted.hi) = q11EdgeS003G018082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P06AtanShifted.lo) = q11EdgeS003G018082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P06AtanValue_exact : atanI q11EdgeS003G018082P06AtanArgument = q11EdgeS003G018082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P06AtanArgument q11EdgeS003G018082P06AtanMagnitude q11EdgeS003G018082P06AtanPositive q11EdgeS003G018082P06AtanValue
    q11EdgeS003G018082P06AtanMagnitude_exact q11EdgeS003G018082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06AtanArgument = N3.frac (2311035859623256282867) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (0 : Int) * 500488442450000000000 ≤ (2311035859623256282867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311035859623256282867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P06AtanPositive.lo = N3.frac (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e7fd8cd6bde2171
  have hBridge10 : q11EdgeS003G018082P06AtanPositive.hi = N3.frac (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6bc580760d43b04
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1492614768679 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1580933022152714507617864829494142855894792134769736586883623747980042447584625494217624148259252982140903499794171713026620840438161980799468326325380391481901056 rfl
  have hInt13 : (4045572521336913603788100655163483089534136989499140972394418695822723569770075695114313346390637275050572621052670905151820943891106018303798238647236005205127531 : Int) * 1099511627776 < ((1492614768679 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1399175523976806121895855517932232983390435393618893442804273091719699975051964877620398474008046157960516671993593818053952645560914455807507673674619608518098943 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P06AtanPositive.lo) = N3.frac (1492614768679) 1099511627776 := root129_rdn_cert (1492614768679 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1492614768681 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1580933061667196415963562829976014288244880528952811573711951526929129810448469938954625392742810160087994744726983804133400548344807215699239275450053384300658687 rfl
  have hInt17 : (4045572521339623996757451890221994080562068809845375676953748994090206932329443828507804749008815950695486200504610228538362687732284116162286385160778917702782613 : Int) * 1099511627776 ≤ (1492614768681 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1399175484462324213550157517450361551040346999435818455975945312770612612188120432883397229524488980013425427060781726947172937654269220907736724549946615699341312 rfl
  have hBridge18 : (rup q11EdgeS003G018082P06AtanPositive.hi) = N3.frac (1492614768681) 1099511627776 := root129_rup_cert (1492614768681 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P06AtanValue.lo = N3.frac (1492614768679) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082P06AtanValue.hi = N3.frac (1492614768681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1492614768679 : Int) * 1099511627776 = (1492614768679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P06AtanPositive.lo) = q11EdgeS003G018082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1492614768681 : Int) * 1099511627776 = (1492614768681 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P06AtanPositive.hi) = q11EdgeS003G018082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P06 : EV := ⟨⟨((-139867592405 : Rat) / 274877906944), ((-559470369617 : Rat) / 1099511627776)⟩, ⟨((731697525623 : Rat) / 2199023255552), ((731697525625 : Rat) / 2199023255552)⟩, ⟨((1492614768679 : Rat) / 1099511627776), ((1492614768681 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082P06AtU_exact : edge q11EdgeS003G018082P06U q11EdgeS003G018082Y = q11EdgeS003G018082P06 := by
  refine q11Edge082_exact q11EdgeS003G018082P06U q11EdgeS003G018082Y q11EdgeS003G018082P06LogArgument q11EdgeS003G018082P06AtanArgument q11EdgeS003G018082P06LogValue q11EdgeS003G018082P06AtanValue q11EdgeS003G018082P06
    q11EdgeS003G018082P06LogArgument_exact q11EdgeS003G018082P06AtanArgument_exact q11EdgeS003G018082P06LogValue_exact q11EdgeS003G018082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P06U = N3.frac (6933107578869768848601) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (6933107578869768848601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6933107578869768848601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P06LogValue.lo = N3.frac (731697525623) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082P06LogValue.hi = N3.frac (731697525625) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (731697525623 : Int) * (2199023255552 : Int) = (731697525623 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) = N3.frac (731697525623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (731697525625 : Int) * (2199023255552 : Int) = (731697525625 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) = N3.frac (731697525625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P06AtanValue.lo = N3.frac (1492614768679) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082P06AtanValue.hi = N3.frac (1492614768681) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((731697525623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1467325729929 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1467325729929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6933107578869768848601 : Int) * (-1467325729929 : Int) * (11184184903966938186329085706240000 : Int) = (-10173127138841365512604968215479329 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10173127138841365512604968215479329) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1492614768679 : Int) * (8737644456224170458069598208 : Int) = (3501733316034467596985390625 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.lo) = N3.frac (3501733316034467596985390625) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10173127138841365512604968215479329 : Int) * 8737644456224170458069598208 + (3501733316034467596985390625 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (-5690908494317246988463668215479329 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.lo)) = N3.frac (-5690908494317246988463668215479329) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((731697525625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1467325729927 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1467325729927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6933107578869768848601 : Int) * (-1467325729927 : Int) * (11184184903966938186329085706240000 : Int) = (-10173127138827499297447228677782127 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10173127138827499297447228677782127) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1492614768681 : Int) * (8737644456224170458069598208 : Int) = (3501733316039159676133359375 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.hi) = N3.frac (3501733316039159676133359375) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10173127138827499297447228677782127 : Int) * 8737644456224170458069598208 + (3501733316039159676133359375 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (-5690908494297374911996528677782127 : Int) * 11184184903966938186329085706240000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.hi)) = N3.frac (-5690908494297374911996528677782127) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-559470369620 : Int) * 11184184903966938186329085706240000 ≤ (-5690908494317246988463668215479329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9785629328504277989081391558557696 rfl
  have hInt80 : (-5690908494317246988463668215479329 : Int) * 1099511627776 < ((-559470369620 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1398555575462660197247694147682303 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.lo))) = N3.frac (-559470369620) 1099511627776 := root129_rdn_cert (-559470369620 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-559470369617 : Int)-1) * 11184184903966938186329085706240000 < (-5690908494297374911996528677782127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9266838664244138084401905766760447 rfl
  have hInt84 : (-5690908494297374911996528677782127 : Int) * 1099511627776 ≤ (-559470369617 : Int) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1917346239722800101927179939479552 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.hi))) = N3.frac (-559470369617) 1099511627776 := root129_rup_cert (-559470369617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P06.g.lo = N3.frac (-139867592405) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-559470369620 : Int) * 274877906944 = (-139867592405 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.lo))) = q11EdgeS003G018082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P06.g.hi = N3.frac (-559470369617) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-559470369617 : Int) * 1099511627776 = (-559470369617 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P06AtanValue.hi))) = q11EdgeS003G018082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P06.l.lo = N3.frac (731697525623) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (731697525623 : Int) * 2199023255552 = (731697525623 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.lo) = q11EdgeS003G018082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P06.l.hi = N3.frac (731697525625) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (731697525625 : Int) * 2199023255552 = (731697525625 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P06LogValue.hi) = q11EdgeS003G018082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P06.a.lo = N3.frac (1492614768679) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1492614768679 : Int) * 1099511627776 = (1492614768679 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082P06AtanValue.lo = q11EdgeS003G018082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P06.a.hi = N3.frac (1492614768681) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1492614768681 : Int) * 1099511627776 = (1492614768681 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082P06AtanValue.hi = q11EdgeS003G018082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P06_exact : edge (q11EdgeS003G018082X - pinnedEdge 6) q11EdgeS003G018082Y = q11EdgeS003G018082P06 := by
  rw [q11EdgeS003G018082P06U_exact]
  exact q11EdgeS003G018082P06AtU_exact

end Li2Lean.P0.Q11Data
end
