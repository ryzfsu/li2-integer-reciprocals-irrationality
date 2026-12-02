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
def q11EdgeS003G018082P08U : Rat := ((5661612964643931787351 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082P08LogArgument : Rat := ((34308259490658493064833373783489053483597201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082P08AtanArgument : Rat := ((5661612964643931787351 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082P08U_exact : q11EdgeS003G018082X - pinnedEdge 8 = q11EdgeS003G018082P08U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (40 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (5661612964643931787351 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 8) = N3.frac (5661612964643931787351) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P08U = N3.frac (5661612964643931787351) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5661612964643931787351 : Int) * 5085978456903348245000 = (5661612964643931787351 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 8) = q11EdgeS003G018082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P08LogArgument_exact : q11EdgeS003G018082P08U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P08LogArgument := by
  have hBridge1 : q11EdgeS003G018082P08U = N3.frac (5661612964643931787351) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5661612964643931787351 : Int) * (5661612964643931787351 : Int) * (25867176864084963361486857491744580025000000 : Int) = (32053861361424250406810873783489053483597201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082P08U * q11EdgeS003G018082P08U) = N3.frac (32053861361424250406810873783489053483597201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08U ^ 2) = (q11EdgeS003G018082P08U * q11EdgeS003G018082P08U) := pow_two q11EdgeS003G018082P08U
  have hBridge8 : (q11EdgeS003G018082P08U ^ 2) = N3.frac (32053861361424250406810873783489053483597201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32053861361424250406810873783489053483597201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P08U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P08LogArgument = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 = (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P08U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P08AtanArgument_exact : q11EdgeS003G018082P08U / q11EdgeS003G018082Y = q11EdgeS003G018082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P08U = N3.frac (5661612964643931787351) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5661612964643931787351 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (5661612964643931787351 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P08U / q11EdgeS003G018082Y) = N3.frac (5661612964643931787351) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P08AtanArgument = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5661612964643931787351 : Int) * 1501465327350000000000 = (5661612964643931787351 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P08U / q11EdgeS003G018082Y) = q11EdgeS003G018082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P08LogK : Int := 0
def q11EdgeS003G018082P08LogDown : Rat := ((729154372681 : Rat) / 549755813888)
def q11EdgeS003G018082P08LogUp : Rat := ((1458308745363 : Rat) / 1099511627776)
def q11EdgeS003G018082P08LogY : Rat := ((179398558793 : Rat) / 1278910186569)
theorem q11EdgeS003G018082P08LogK_exact : logRed q11EdgeS003G018082P08LogArgument = q11EdgeS003G018082P08LogK := by
  have hBridge1 : q11EdgeS003G018082P08LogArgument = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12072446821700583997341330870121124383757199 : Int) * 34308259490658493064833373783489053483597201 + (16011976893433228044134480803034822536312732 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P08LogArgument.num = (34308259490658493064833373783489053483597201 : Int) ∧ q11EdgeS003G018082P08LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-12072446821700583997341330870121124383757199) (16011976893433228044134480803034822536312732) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34308259490658493064833373783489053483597201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34308259490658493064833373783489053483597201 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34308259490658493064833373783489053483597201 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34308259490658493064833373783489053483597201 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P08LogArgument / pow2z (0 : Int)) = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34308259490658493064833373783489053483597201 : Int) * 3 ≤ (4 : Int) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543928984364374251447308616511159649208397 rfl
  have hBridge42 : (q11EdgeS003G018082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt45 : (2 : Int) * 25867176864084963361486857491744580025000000 ≤ (34308259490658493064833373783489053483597201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51190424743805552471526406366978000400791603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34308259490658493064833373783489053483597201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G018082P08LogDown_exact : rdn (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK) = q11EdgeS003G018082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogArgument = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34308259490658493064833373783489053483597201 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK) = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25867176864084963361486857491744580025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1458308745362 : Int) * 25867176864084963361486857491744580025000000 ≤ (34308259490658493064833373783489053483597201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14623857974512691255764219606125193377454976 rfl
  have hInt18 : (34308259490658493064833373783489053483597201 : Int) * 1099511627776 < ((1458308745362 : Int)+1) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11243318889572272105722637885619386647545023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK)) = N3.frac (1458308745362) 1099511627776 := root129_rdn_cert (1458308745362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P08LogDown = N3.frac (729154372681) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458308745362 : Int) * 549755813888 = (729154372681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK)) = q11EdgeS003G018082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P08LogUp_exact : rup (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK) = q11EdgeS003G018082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G018082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogArgument = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34308259490658493064833373783489053483597201 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (34308259490658493064833373783489053483597201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK) = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25867176864084963361486857491744580025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1458308745363 : Int)-1) * 25867176864084963361486857491744580025000000 < (34308259490658493064833373783489053483597201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14623857974512691255764219606125193377454975 rfl
  have hInt18 : (34308259490658493064833373783489053483597201 : Int) * 1099511627776 ≤ (1458308745363 : Int) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11243318889572272105722637885619386647545024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK)) = N3.frac (1458308745363) 1099511627776 := root129_rup_cert (1458308745363 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P08LogUp = N3.frac (1458308745363) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1458308745363 : Int) * 1099511627776 = (1458308745363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P08LogArgument / pow2z q11EdgeS003G018082P08LogK)) = q11EdgeS003G018082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P08LogY_exact : logCoordinate q11EdgeS003G018082P08LogDown = q11EdgeS003G018082P08LogY := by
  have hBridge1 : q11EdgeS003G018082P08LogDown = N3.frac (729154372681) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((729154372681 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (179398558793 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P08LogDown - (1 : Rat)) = N3.frac (179398558793) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((729154372681 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1278910186569 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P08LogDown + (1 : Rat)) = N3.frac (1278910186569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179398558793 : Int) * 549755813888 * (1278910186569 : Int) = (179398558793 : Int) * 549755813888 * (1278910186569 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P08LogDown - (1 : Rat)) / (q11EdgeS003G018082P08LogDown + (1 : Rat))) = N3.frac (179398558793) (1278910186569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P08LogDown = ((q11EdgeS003G018082P08LogDown - (1 : Rat)) / (q11EdgeS003G018082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P08LogDown = N3.frac (179398558793) (1278910186569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt23 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179398558793 : Int) * 1278910186569 = (179398558793 : Int) * 1278910186569 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P08LogDown = q11EdgeS003G018082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P08LogH0 : Rat := ((4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852 : Rat) / 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385)
def q11EdgeS003G018082P08LogH1 : Rat := ((929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083 : Rat) / 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785)
def q11EdgeS003G018082P08LogH2 : Rat := ((341732352166081330443476495370597319976796743723602587113317746147496111712 : Rat) / 1684616339976993154450006774439873185222418797327909594133186641515005971185)
def q11EdgeS003G018082P08LogH3 : Rat := ((29885083556197431672350078232934943580819134863255 : Rat) / 205992264263079910182265295536222137900784498846317)
def q11EdgeS003G018082P08LogH4 : Rat := ((2031264278275838618495668 : Rat) / 17991723918409498267909371)
def q11EdgeS003G018082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P08LogP1 : Rat := ((32183842897005477616849 : Rat) / 1635611265309954387991761)
def q11EdgeS003G018082P08LogP2 : Rat := ((1035799743619129934129236382347392344448688801 : Rat) / 2675224211208830002367081760210677115594603881121)
def q11EdgeS003G018082P08LogP3 : Rat := ((33336016221396629717973140250411005856708560331504462246392315208049 : Rat) / 4375626857083099102467550063480190091486802070981583361384900367571444081)
def q11EdgeS003G018082P08LogP4 : Rat := ((1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601 : Rat) / 7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641)
def q11EdgeS003G018082P08LogP5 : Rat := ((34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249 : Rat) / 11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801)
def q11EdgeS003G018082P08LogP6 : Rat := ((1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401 : Rat) / 19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561)
theorem q11EdgeS003G018082P08LogH6_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 6 0 = q11EdgeS003G018082P08LogH6 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P08LogH5_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 5 1 = q11EdgeS003G018082P08LogH5 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1635611265309954387991761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH6)) = q11EdgeS003G018082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 5 0 q11EdgeS003G018082P08LogH6 q11EdgeS003G018082P08LogH5 q11EdgeS003G018082P08LogH6_exact hBridge32
theorem q11EdgeS003G018082P08LogH4_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 4 2 = q11EdgeS003G018082P08LogH4 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH4 = N3.frac (2031264278275838618495668) (17991723918409498267909371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (1 : Int) * (17991723918409498267909371 : Int) = (32183842897005477616849 : Int) * 1635611265309954387991761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH5) = N3.frac (32183842897005477616849) (17991723918409498267909371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17991723918409498267909371 + (32183842897005477616849 : Int) * 9) * (17991723918409498267909371 : Int) = (2031264278275838618495668 : Int) * 9 * 17991723918409498267909371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH5)) = N3.frac (2031264278275838618495668) (17991723918409498267909371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2031264278275838618495668 : Int) * 17991723918409498267909371 = (2031264278275838618495668 : Int) * 17991723918409498267909371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH5)) = q11EdgeS003G018082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 4 1 q11EdgeS003G018082P08LogH5 q11EdgeS003G018082P08LogH4 q11EdgeS003G018082P08LogH5_exact hBridge32
theorem q11EdgeS003G018082P08LogH3_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 3 3 = q11EdgeS003G018082P08LogH3 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH3 = N3.frac (29885083556197431672350078232934943580819134863255) (205992264263079910182265295536222137900784498846317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH4 = N3.frac (2031264278275838618495668) (17991723918409498267909371) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17991723918409498267909371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29427466323297130026037899362317448271540642692331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (2031264278275838618495668 : Int) * (29427466323297130026037899362317448271540642692331 : Int) = (65373890414328806616025552945356472754070310132 : Int) * 1635611265309954387991761 * 17991723918409498267909371 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH4) = N3.frac (65373890414328806616025552945356472754070310132) (29427466323297130026037899362317448271540642692331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29427466323297130026037899362317448271540642692331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205992264263079910182265295536222137900784498846317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29427466323297130026037899362317448271540642692331 + (65373890414328806616025552945356472754070310132 : Int) * 7) * (205992264263079910182265295536222137900784498846317 : Int) = (29885083556197431672350078232934943580819134863255 : Int) * 7 * 29427466323297130026037899362317448271540642692331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH4)) = N3.frac (29885083556197431672350078232934943580819134863255) (205992264263079910182265295536222137900784498846317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205992264263079910182265295536222137900784498846317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205992264263079910182265295536222137900784498846317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29885083556197431672350078232934943580819134863255 : Int) * 205992264263079910182265295536222137900784498846317 = (29885083556197431672350078232934943580819134863255 : Int) * 205992264263079910182265295536222137900784498846317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH4)) = q11EdgeS003G018082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 3 2 q11EdgeS003G018082P08LogH4 q11EdgeS003G018082P08LogH3 q11EdgeS003G018082P08LogH4_exact hBridge32
theorem q11EdgeS003G018082P08LogH2_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 2 4 = q11EdgeS003G018082P08LogH2 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH2 = N3.frac (341732352166081330443476495370597319976796743723602587113317746147496111712) (1684616339976993154450006774439873185222418797327909594133186641515005971185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH3 = N3.frac (29885083556197431672350078232934943580819134863255) (205992264263079910182265295536222137900784498846317) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205992264263079910182265295536222137900784498846317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (336923267995398630890001354887974637044483759465581918826637328303001194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (29885083556197431672350078232934943580819134863255 : Int) * (336923267995398630890001354887974637044483759465581918826637328303001194237 : Int) = (961816834136539910695028096524536586462596851604133657336083568898983495 : Int) * 1635611265309954387991761 * 205992264263079910182265295536222137900784498846317 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH3) = N3.frac (961816834136539910695028096524536586462596851604133657336083568898983495) (336923267995398630890001354887974637044483759465581918826637328303001194237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (336923267995398630890001354887974637044483759465581918826637328303001194237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1684616339976993154450006774439873185222418797327909594133186641515005971185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 336923267995398630890001354887974637044483759465581918826637328303001194237 + (961816834136539910695028096524536586462596851604133657336083568898983495 : Int) * 5) * (1684616339976993154450006774439873185222418797327909594133186641515005971185 : Int) = (341732352166081330443476495370597319976796743723602587113317746147496111712 : Int) * 5 * 336923267995398630890001354887974637044483759465581918826637328303001194237 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH3)) = N3.frac (341732352166081330443476495370597319976796743723602587113317746147496111712) (1684616339976993154450006774439873185222418797327909594133186641515005971185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1684616339976993154450006774439873185222418797327909594133186641515005971185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1684616339976993154450006774439873185222418797327909594133186641515005971185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (341732352166081330443476495370597319976796743723602587113317746147496111712 : Int) * 1684616339976993154450006774439873185222418797327909594133186641515005971185 = (341732352166081330443476495370597319976796743723602587113317746147496111712 : Int) * 1684616339976993154450006774439873185222418797327909594133186641515005971185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH3)) = q11EdgeS003G018082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 2 3 q11EdgeS003G018082P08LogH3 q11EdgeS003G018082P08LogH2 q11EdgeS003G018082P08LogH3_exact hBridge32
theorem q11EdgeS003G018082P08LogH1_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 1 5 = q11EdgeS003G018082P08LogH1 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH1 = N3.frac (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083) (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH2 = N3.frac (341732352166081330443476495370597319976796743723602587113317746147496111712) (1684616339976993154450006774439873185222418797327909594133186641515005971185) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1684616339976993154450006774439873185222418797327909594133186641515005971185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (341732352166081330443476495370597319976796743723602587113317746147496111712 : Int) * (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) = (10998260334937311070007664194261393462675643539680695600650243818983293748815957939204675637435488 : Int) * 1635611265309954387991761 * 1684616339976993154450006774439873185222418797327909594133186641515005971185 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH2) = N3.frac (10998260334937311070007664194261393462675643539680695600650243818983293748815957939204675637435488) (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 + (10998260334937311070007664194261393462675643539680695600650243818983293748815957939204675637435488 : Int) * 3) * (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) = (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083 : Int) * 3 * 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH2)) = N3.frac (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083) (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083 : Int) * 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 = (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083 : Int) * 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH2)) = q11EdgeS003G018082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 1 4 q11EdgeS003G018082P08LogH2 q11EdgeS003G018082P08LogH1 q11EdgeS003G018082P08LogH2_exact hBridge32
theorem q11EdgeS003G018082P08LogH0_exact : hsum (q11EdgeS003G018082P08LogY ^ 2) 0 6 = q11EdgeS003G018082P08LogH0 := by
  have hBridge1 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt2 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge6 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge8 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P08LogH0 = N3.frac (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852) (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P08LogH1 = N3.frac (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083) (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785) := rfl
  have hInt19 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32183842897005477616849 : Int) * (929457414798802001371609415141875235692365992061646088300063152588035307691131672239388067498571083 : Int) * (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) = (29913511417341497687548785832759893600340582282254051195202613770931814672312817819650577581926179524899127173247664977467 : Int) * 1635611265309954387991761 * 2755377463391594070904805252842841526689071045565896178098238726307156041826947142900550175583406785 := rfl
  have hBridge23 : ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH1) = N3.frac (29913511417341497687548785832759893600340582282254051195202613770931814672312817819650577581926179524899127173247664977467) (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 + (29913511417341497687548785832759893600340582282254051195202613770931814672312817819650577581926179524899127173247664977467 : Int) * 1) * (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) = (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852 : Int) * 1 * 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH1)) = N3.frac (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852) (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852 : Int) * 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 = (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852 : Int) * 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P08LogY ^ 2) * q11EdgeS003G018082P08LogH1)) = q11EdgeS003G018082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 0 5 q11EdgeS003G018082P08LogH1 q11EdgeS003G018082P08LogH0 q11EdgeS003G018082P08LogH1_exact hBridge32
theorem q11EdgeS003G018082P08LogP0_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P08LogP0 := by
  have hBridge1 : q11EdgeS003G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P08LogP1_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P08LogP1 := by
  have hBridge1 : q11EdgeS003G018082P08LogP1 = N3.frac (32183842897005477616849) (1635611265309954387991761) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32183842897005477616849 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP0 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32183842897005477616849 : Int) * 1635611265309954387991761 = (32183842897005477616849 : Int) * 1635611265309954387991761 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP0 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 0 q11EdgeS003G018082P08LogP0 q11EdgeS003G018082P08LogP1 q11EdgeS003G018082P08LogP0_exact hBridge19
theorem q11EdgeS003G018082P08LogP2_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P08LogP2 := by
  have hBridge1 : q11EdgeS003G018082P08LogP2 = N3.frac (1035799743619129934129236382347392344448688801) (2675224211208830002367081760210677115594603881121) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP1 = N3.frac (32183842897005477616849) (1635611265309954387991761) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2675224211208830002367081760210677115594603881121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32183842897005477616849 : Int) * (32183842897005477616849 : Int) * (2675224211208830002367081760210677115594603881121 : Int) = (1035799743619129934129236382347392344448688801 : Int) * 1635611265309954387991761 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP1 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (1035799743619129934129236382347392344448688801) (2675224211208830002367081760210677115594603881121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2675224211208830002367081760210677115594603881121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2675224211208830002367081760210677115594603881121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1035799743619129934129236382347392344448688801 : Int) * 2675224211208830002367081760210677115594603881121 = (1035799743619129934129236382347392344448688801 : Int) * 2675224211208830002367081760210677115594603881121 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP1 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 1 q11EdgeS003G018082P08LogP1 q11EdgeS003G018082P08LogP2 q11EdgeS003G018082P08LogP1_exact hBridge19
theorem q11EdgeS003G018082P08LogP3_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P08LogP3 := by
  have hBridge1 : q11EdgeS003G018082P08LogP3 = N3.frac (33336016221396629717973140250411005856708560331504462246392315208049) (4375626857083099102467550063480190091486802070981583361384900367571444081) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP2 = N3.frac (1035799743619129934129236382347392344448688801) (2675224211208830002367081760210677115594603881121) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (2675224211208830002367081760210677115594603881121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4375626857083099102467550063480190091486802070981583361384900367571444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1035799743619129934129236382347392344448688801 : Int) * (32183842897005477616849 : Int) * (4375626857083099102467550063480190091486802070981583361384900367571444081 : Int) = (33336016221396629717973140250411005856708560331504462246392315208049 : Int) * 2675224211208830002367081760210677115594603881121 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP2 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (33336016221396629717973140250411005856708560331504462246392315208049) (4375626857083099102467550063480190091486802070981583361384900367571444081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4375626857083099102467550063480190091486802070981583361384900367571444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4375626857083099102467550063480190091486802070981583361384900367571444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33336016221396629717973140250411005856708560331504462246392315208049 : Int) * 4375626857083099102467550063480190091486802070981583361384900367571444081 = (33336016221396629717973140250411005856708560331504462246392315208049 : Int) * 4375626857083099102467550063480190091486802070981583361384900367571444081 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP2 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 2 q11EdgeS003G018082P08LogP2 q11EdgeS003G018082P08LogP3 q11EdgeS003G018082P08LogP2_exact hBridge19
theorem q11EdgeS003G018082P08LogP4_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P08LogP4 := by
  have hBridge1 : q11EdgeS003G018082P08LogP4 = N3.frac (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601) (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP3 = N3.frac (33336016221396629717973140250411005856708560331504462246392315208049) (4375626857083099102467550063480190091486802070981583361384900367571444081) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (4375626857083099102467550063480190091486802070981583361384900367571444081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33336016221396629717973140250411005856708560331504462246392315208049 : Int) * (32183842897005477616849 : Int) * (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 : Int) = (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601 : Int) * 4375626857083099102467550063480190091486802070981583361384900367571444081 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP3 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601) (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601 : Int) * 7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 = (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601 : Int) * 7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP3 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 3 q11EdgeS003G018082P08LogP3 q11EdgeS003G018082P08LogP4 q11EdgeS003G018082P08LogP3_exact hBridge19
theorem q11EdgeS003G018082P08LogP5_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P08LogP5 := by
  have hBridge1 : q11EdgeS003G018082P08LogP5 = N3.frac (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249) (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP4 = N3.frac (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601) (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1072881108881455302692661822578230035963220290629041597082112359551872408813200728142817601 : Int) * (32183842897005477616849 : Int) * (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 : Int) = (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249 : Int) * 7156824580237906677674818838552835134257327391080249813242178509888716991758304267274156300216641 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP4 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249) (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249 : Int) * 11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 = (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249 : Int) * 11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP4 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 4 q11EdgeS003G018082P08LogP4 q11EdgeS003G018082P08LogP5 q11EdgeS003G018082P08LogP4_exact hBridge19
theorem q11EdgeS003G018082P08LogP6_exact : (q11EdgeS003G018082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P08LogP6 := by
  have hBridge1 : q11EdgeS003G018082P08LogP6 = N3.frac (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401) (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561) := rfl
  have hBridge2 : q11EdgeS003G018082P08LogP5 = N3.frac (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249) (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801) := rfl
  have hBridge3 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hInt4 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge8 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge10 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge9.trans hBridge8
  have hInt11 : (11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34529437055405785690227192035717112689234955465273346077576926103780337775330202936670461653912524263169571359249 : Int) * (32183842897005477616849 : Int) * (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 : Int) = (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401 : Int) * 11705782907284305724755689880134465066276224076936708050899822713290382965724801531393853991790712835452786454813223094801 * 1635611265309954387991761 := rfl
  have hBridge15 : (q11EdgeS003G018082P08LogP5 * (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401) (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401 : Int) * 19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 = (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401 : Int) * 19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 := rfl
  have hBridge19 : (q11EdgeS003G018082P08LogP5 * (q11EdgeS003G018082P08LogY ^ 2)) = q11EdgeS003G018082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08LogY ^ 2) 5 q11EdgeS003G018082P08LogP5 q11EdgeS003G018082P08LogP6 q11EdgeS003G018082P08LogP5_exact hBridge19
def q11EdgeS003G018082P08LogPositive : QI := ⟨((155257234395 : Rat) / 549755813888), ((77628617207 : Rat) / 274877906944)⟩
theorem q11EdgeS003G018082P08LogPositive_exact : logPos q11EdgeS003G018082P08LogArgument q11EdgeS003G018082P08LogK = q11EdgeS003G018082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P08LogArgument q11EdgeS003G018082P08LogK q11EdgeS003G018082P08LogDown q11EdgeS003G018082P08LogUp q11EdgeS003G018082P08LogY q11EdgeS003G018082P08LogH0 q11EdgeS003G018082P08LogP6 q11EdgeS003G018082P08LogPositive
    q11EdgeS003G018082P08LogDown_exact q11EdgeS003G018082P08LogUp_exact q11EdgeS003G018082P08LogY_exact q11EdgeS003G018082P08LogH0_exact q11EdgeS003G018082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08LogDown = N3.frac (729154372681) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082P08LogUp = N3.frac (1458308745363) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P08LogY = N3.frac (179398558793) (1278910186569) := rfl
  have hBridge7 : q11EdgeS003G018082P08LogH0 = N3.frac (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852) (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385) := rfl
  have hBridge8 : q11EdgeS003G018082P08LogP6 = N3.frac (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401) (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (729154372681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 729154372680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1278910186569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278910186568 rfl
  have hInt15 : (0 : Int) * 1278910186569 ≤ (179398558793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179398558793 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179398558793 : Int) * (4536639930721799201718489389684528944116686851902886650791634358387729256476361407406284364421350621174221912276338556475852 : Int) * (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) = (813866665334266141016234885410466653503627657653470094748457876435779879707740697961292531188320306837190720425535610986705885906766636 : Int) * 1278910186569 * 4506726419304457704030940603851769050516346269620632599596431744616797441804048589586633786839424441649322785103090891498385 := rfl
  have hBridge21 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0) = N3.frac (813866665334266141016234885410466653503627657653470094748457876435779879707740697961292531188320306837190720425535610986705885906766636) (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (813866665334266141016234885410466653503627657653470094748457876435779879707740697961292531188320306837190720425535610986705885906766636 : Int) * (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) = (1627733330668532282032469770820933307007255315306940189496915752871559759415481395922585062376640613674381440851071221973411771813533272 : Int) * 1 * 5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) = N3.frac (1627733330668532282032469770820933307007255315306940189496915752871559759415481395922585062376640613674381440851071221973411771813533272) (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24486155614049381778115693394684481659875475003986737505550513441989432244000546959961869500340252769324333911723391177242623319556627449850510524939291111209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179398558793 : Int) * (1111289977513219230265323832393198039086515792481413094415223310071109852190341428713723238026127961667266247546576622858574530154386401 : Int) * (24486155614049381778115693394684481659875475003986737505550513441989432244000546959961869500340252769324333911723391177242623319556627449850510524939291111209 : Int) = (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 1278910186569 * 19146110392426919778106119518342861688598973050304504995104675864842061455678650753729095110568145597216362359090070610259705244320303791709934561 := rfl
  have hBridge31 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) = N3.frac (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993) (24486155614049381778115693394684481659875475003986737505550513441989432244000546959961869500340252769324333911723391177242623319556627449850510524939291111209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1278910186569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179398558793 : Int) * (179398558793 : Int) * (1635611265309954387991761 : Int) = (32183842897005477616849 : Int) * 1278910186569 * 1278910186569 := rfl
  have hBridge36 : (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) = N3.frac (32183842897005477616849) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082P08LogY ^ 2) = (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogY) := pow_two q11EdgeS003G018082P08LogY
  have hBridge38 : (q11EdgeS003G018082P08LogY ^ 2) = N3.frac (32183842897005477616849) (1635611265309954387991761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1635611265309954387991761 - (32183842897005477616849 : Int) * 1) * (1635611265309954387991761 : Int) = (1603427422412948910374912 : Int) * 1 * 1635611265309954387991761 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2)) = N3.frac (1603427422412948910374912) (1635611265309954387991761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24486155614049381778115693394684481659875475003986737505550513441989432244000546959961869500340252769324333911723391177242623319556627449850510524939291111209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1635611265309954387991761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24004342727241675683924429321919015048457538681902056223769244215589053795673448070314444263106893760509142926717645465370622793433171648639797784104117731328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1603427422412948910374912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 1635611265309954387991761 * (24004342727241675683924429321919015048457538681902056223769244215589053795673448070314444263106893760509142926717645465370622793433171648639797784104117731328 : Int) = (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 24486155614049381778115693394684481659875475003986737505550513441989432244000546959961869500340252769324333911723391177242623319556627449850510524939291111209 * (1603427422412948910374912 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))) = N3.frac (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993) (24004342727241675683924429321919015048457538681902056223769244215589053795673448070314444263106893760509142926717645465370622793433171648639797784104117731328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (24004342727241675683924429321919015048457538681902056223769244215589053795673448070314444263106893760509142926717645465370622793433171648639797784104117731328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * (12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 : Int) = (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 1 * 24004342727241675683924429321919015048457538681902056223769244215589053795673448070314444263106893760509142926717645465370622793433171648639797784104117731328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2)))) = N3.frac (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993) (12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G018082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G018082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G018082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1458308745363 : Int) * 549755813888 - (729154372681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1458308745362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (729154372681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1458308745362 : Int) = (1 : Int) * 1099511627776 * (729154372681 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) / q11EdgeS003G018082P08LogDown) = N3.frac (1) (1458308745362) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1627733330668532282032469770820933307007255315306940189496915752871559759415481395922585062376640613674381440851071221973411771813533272 : Int) * 12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 - (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065) * (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Int) = (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141 : Int) * 5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 * 12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) = N3.frac (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141) (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141 : Int) * 1 + (0 : Int) * 31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120) * (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Int) = (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141 : Int) * 31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogK : Rat) * L2.lo)) = N3.frac (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141) (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1627733330668532282032469770820933307007255315306940189496915752871559759415481395922585062376640613674381440851071221973411771813533272 : Int) * 12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 + (199363820366976908015451902534775216308354615410999774378169498946016069828930506625842496682960650401306314214069018281773370572074040126638173993 : Int) * 5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065) * (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) = (186425161351642792890440634266068545173583311650371178083150878593537503227267541908032561452690834403509645981557319572115683007074047749910345500914307146191 : Int) * 5763698325728105325475579631020623476416560393464730414801675996614542577708897701647783126915487289514314057168696665944764096312191065 * 12002171363620837841962214660959507524228769340951028111884622107794526897836724035157222131553446880254571463358822732685311396716585824319898892052058865664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) = N3.frac (186425161351642792890440634266068545173583311650371178083150878593537503227267541908032561452690834403509645981557319572115683007074047749910345500914307146191) (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1458308745362 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((186425161351642792890440634266068545173583311650371178083150878593537503227267541908032561452690834403509645981557319572115683007074047749910345500914307146191 : Int) * 1458308745362 + (1 : Int) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520) * (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) = (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151 : Int) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 * 1458308745362 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) / q11EdgeS003G018082P08LogDown)) = N3.frac (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151) (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151 : Int) * 1 + (0 : Int) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520) * (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Int) = (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151 : Int) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) / q11EdgeS003G018082P08LogDown)) + ((q11EdgeS003G018082P08LogK : Rat) * L2.hi)) = N3.frac (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151) (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (310514468790 : Int) * 31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 ≤ (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22181316670508623541921750608899403831475089113878644519474586229177441623788633029738544582513047114540486599809693130313683916527246048869024667447764975616 rfl
  have hInt114 : (8877388634748227269051103542112801709274192278878674780378138257711374206819322582230962177326102846113522592257791667074670999813284618427723861284957524141 : Int) * 1099511627776 < ((310514468790 : Int)+1) * 31434258333292670538472466969179662563456300654871740293031153139461856161000943901602248439782837067333401451654059537985339372352962873218782812517297029120 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9252941662784046996550716360280258731981211540993095773556566910284414537212310871863703857269789952792914851844366407671655455825716824349758145069532053503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogK : Rat) * L2.lo))) = N3.frac (310514468790) 1099511627776 := root129_rdn_cert (310514468790 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((310514468828 : Int)-1) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 < (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651407156933779802548449415063062665055193938439017093182033922854068595101225387151228008660020741117155072543590652857308528129490009922495444043966642651135 rfl
  have hInt118 : (186425161352095453842449999619411832947971925591998404673555265505739189402928299249093302101592078633745122740677185402504942463717284298227526846382255219151 : Int) * 1099511627776 ≤ (310514468828 : Int) * 660119424999146081307921806352772913832582313752306546153654215928698979381019821933647217235439578414001430484735250297692126819412220337594439062863237611520 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8712268065366278759472391289710248777388375313289452971620293074630384279794434782419208575418837296846357941144597440383598689922210415098995018896594960384 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) / q11EdgeS003G018082P08LogDown)) + ((q11EdgeS003G018082P08LogK : Rat) * L2.hi))) = N3.frac (310514468828) 1099511627776 := root129_rup_cert (310514468828 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082P08LogPositive.lo = N3.frac (155257234395) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G018082P08LogPositive.hi = N3.frac (77628617207) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (310514468790 : Int) * 549755813888 = (155257234395 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogK : Rat) * L2.lo))) = q11EdgeS003G018082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (310514468828 : Int) * 274877906944 = (77628617207 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P08LogY * q11EdgeS003G018082P08LogP6) / ((1 : Rat) - (q11EdgeS003G018082P08LogY ^ 2))))) + ((q11EdgeS003G018082P08LogUp - q11EdgeS003G018082P08LogDown) / q11EdgeS003G018082P08LogDown)) + ((q11EdgeS003G018082P08LogK : Rat) * L2.hi))) = q11EdgeS003G018082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082P08LogValue : QI := ⟨((155257234395 : Rat) / 549755813888), ((77628617207 : Rat) / 274877906944)⟩
theorem q11EdgeS003G018082P08LogValue_exact : logI q11EdgeS003G018082P08LogArgument = q11EdgeS003G018082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P08LogArgument q11EdgeS003G018082P08LogK q11EdgeS003G018082P08LogPositive q11EdgeS003G018082P08LogValue q11EdgeS003G018082P08LogK_exact q11EdgeS003G018082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08LogArgument = N3.frac (34308259490658493064833373783489053483597201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (34308259490658493064833373783489053483597201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34308259490658493064833373783489053483597200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P08LogPositive.lo = N3.frac (155257234395) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G018082P08LogPositive.hi = N3.frac (77628617207) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G018082P08LogValue.lo = N3.frac (155257234395) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G018082P08LogValue.hi = N3.frac (77628617207) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (155257234395 : Int) * 549755813888 = (155257234395 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G018082P08LogPositive.lo = q11EdgeS003G018082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (77628617207 : Int) * 274877906944 = (77628617207 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G018082P08LogPositive.hi = q11EdgeS003G018082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P08AtanMagnitude : Rat := ((5661612964643931787351 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082P08AtanReduced : Rat := ((1501465327350000000000 : Rat) / 5661612964643931787351)
def q11EdgeS003G018082P08AtanRatio : Rat := ((344248344756068212649 : Rat) / 24147917185925727149404)
def q11EdgeS003G018082P08AtanDown : Rat := ((15674439123 : Rat) / 1099511627776)
def q11EdgeS003G018082P08AtanUp : Rat := ((3918609781 : Rat) / 274877906944)
def q11EdgeS003G018082P08AtanIndex : Nat := 1
theorem q11EdgeS003G018082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P08AtanArgument = q11EdgeS003G018082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P08AtanArgument = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (5661612964643931787351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5661612964643931787351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P08AtanMagnitude = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5661612964643931787351 : Int) * 1501465327350000000000 = (5661612964643931787351 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P08AtanArgument = q11EdgeS003G018082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P08AtanMagnitude = q11EdgeS003G018082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P08AtanMagnitude = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (5661612964643931787351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4160147637293931787350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (5661612964643931787351 : Int) = (1501465327350000000000 : Int) * 1 * (5661612964643931787351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P08AtanMagnitude) = N3.frac (1501465327350000000000) (5661612964643931787351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P08AtanReduced = N3.frac (1501465327350000000000) (5661612964643931787351) := rfl
  have hInt14 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 5661612964643931787351 = (1501465327350000000000 : Int) * 5661612964643931787351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P08AtanMagnitude) = q11EdgeS003G018082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P08AtanIndex_exact : atIdx q11EdgeS003G018082P08AtanReduced = q11EdgeS003G018082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P08AtanReduced = N3.frac (1501465327350000000000) (5661612964643931787351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5661612964643931787351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5661612964643931787350 rfl
  have hInt12 : (1 : Int) * 5661612964643931787351 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6350109654156068212649 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5661612964643931787351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5661612964643931787350 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1501465327350000000000 : Int) * 8 < (3 : Int) * 5661612964643931787351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4973116275131795362052 rfl
  have hBridge25 : q11EdgeS003G018082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P08AtanIndex]
theorem q11EdgeS003G018082P08AtanRatio_exact : (q11EdgeS003G018082P08AtanReduced - (q11EdgeS003G018082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P08AtanReduced * ((q11EdgeS003G018082P08AtanIndex : Rat) / 4)) = q11EdgeS003G018082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P08AtanReduced = N3.frac (1501465327350000000000) (5661612964643931787351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22646451858575727149404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 4 - (1 : Int) * 5661612964643931787351) * (22646451858575727149404 : Int) = (344248344756068212649 : Int) * 5661612964643931787351 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P08AtanReduced - ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (344248344756068212649) (22646451858575727149404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (1 : Int) * (5661612964643931787351 : Int) = (375366331837500000000 : Int) * 5661612964643931787351 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P08AtanReduced * ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (375366331837500000000) (5661612964643931787351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5661612964643931787351 + (375366331837500000000 : Int) * 1) * (5661612964643931787351 : Int) = (6036979296481431787351 : Int) * 1 * 5661612964643931787351 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P08AtanReduced * ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6036979296481431787351) (5661612964643931787351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22646451858575727149404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5661612964643931787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24147917185925727149404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6036979296481431787351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (344248344756068212649 : Int) * 5661612964643931787351 * (24147917185925727149404 : Int) = (344248344756068212649 : Int) * 22646451858575727149404 * (6036979296481431787351 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P08AtanReduced - ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P08AtanReduced * ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (344248344756068212649) (24147917185925727149404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P08AtanRatio = N3.frac (344248344756068212649) (24147917185925727149404) := rfl
  have hInt35 : (24147917185925727149404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24147917185925727149404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (344248344756068212649 : Int) * 24147917185925727149404 = (344248344756068212649 : Int) * 24147917185925727149404 := rfl
  have hBridge38 : ((q11EdgeS003G018082P08AtanReduced - ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P08AtanReduced * ((q11EdgeS003G018082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P08AtanDown_exact : rdn q11EdgeS003G018082P08AtanRatio = q11EdgeS003G018082P08AtanDown := by
  have hBridge1 : q11EdgeS003G018082P08AtanRatio = N3.frac (344248344756068212649) (24147917185925727149404) := rfl
  have hInt2 : 0 < (24147917185925727149404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15674439123 : Int) * 24147917185925727149404 ≤ (344248344756068212649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23899911540551579205932 rfl
  have hInt4 : (344248344756068212649 : Int) * 1099511627776 < ((15674439123 : Int)+1) * 24147917185925727149404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248005645374147943471 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P08AtanRatio) = N3.frac (15674439123) 1099511627776 := root129_rdn_cert (15674439123 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15674439123 : Int) * 1099511627776 = (15674439123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P08AtanRatio) = q11EdgeS003G018082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P08AtanUp_exact : rup q11EdgeS003G018082P08AtanRatio = q11EdgeS003G018082P08AtanUp := by
  have hBridge1 : q11EdgeS003G018082P08AtanRatio = N3.frac (344248344756068212649) (24147917185925727149404) := rfl
  have hInt2 : 0 < (24147917185925727149404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15674439124 : Int)-1) * 24147917185925727149404 < (344248344756068212649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23899911540551579205931 rfl
  have hInt4 : (344248344756068212649 : Int) * 1099511627776 ≤ (15674439124 : Int) * 24147917185925727149404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248005645374147943472 rfl
  have hBridge5 : (rup q11EdgeS003G018082P08AtanRatio) = N3.frac (15674439124) 1099511627776 := root129_rup_cert (15674439124 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P08AtanUp = N3.frac (3918609781) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15674439124 : Int) * 274877906944 = (3918609781 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P08AtanRatio) = q11EdgeS003G018082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P08AtanH0 : Rat := ((142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS003G018082P08AtanH1 : Rat := ((117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143 : Rat) / (165 * 2 ^ 320))
def q11EdgeS003G018082P08AtanH2 : Rat := ((19432496866847446893575167623711328268736042819758920835954933649627052451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS003G018082P08AtanH3 : Rat := ((16073977273896649444967777604245753626145022408311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G018082P08AtanH4 : Rat := ((13295972823384535224685775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P08AtanP1 : Rat := ((245688041820633009129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082P08AtanP2 : Rat := ((60362613893657114459116788250117397338641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082P08AtanP3 : Rat := ((14830372406707552255616999340507346561485070957803700057453689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082P08AtanP4 : Rat := ((3643645156074726908207780245284531484125505444651529724779920861671619989631726881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082P08AtanP5 : Rat := ((895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082P08AtanP6 : Rat := ((219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082P08AtanH6_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 6 0 = q11EdgeS003G018082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P08AtanH5_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 5 1 = q11EdgeS003G018082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-245688041820633009129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH6)) = q11EdgeS003G018082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 5 0 q11EdgeS003G018082P08AtanH6 q11EdgeS003G018082P08AtanH5 q11EdgeS003G018082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2193398b9b2d5143 : q11EdgeS003G018082P08AtanH4 = N3.frac (13295972823384535224685775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanH4_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 4 2 = q11EdgeS003G018082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH4 = N3.frac (13295972823384535224685775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2193398b9b2d5143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-245688041820633009129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-245688041820633009129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH5) = N3.frac (-245688041820633009129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-245688041820633009129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295972823384535224685775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH5)) = N3.frac (13295972823384535224685775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295972823384535224685775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295972823384535224685775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH5)) = q11EdgeS003G018082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 4 1 q11EdgeS003G018082P08AtanH5 q11EdgeS003G018082P08AtanH4 q11EdgeS003G018082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8503e8642866797c : q11EdgeS003G018082P08AtanH3 = N3.frac (16073977273896649444967777604245753626145022408311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanH3_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 3 3 = q11EdgeS003G018082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH3 = N3.frac (16073977273896649444967777604245753626145022408311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8503e8642866797c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH4 = N3.frac (13295972823384535224685775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2193398b9b2d5143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-245688041820633009129 : Int) * (13295972823384535224685775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-362962391897522181822222233337084295747937775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH4) = N3.frac (-362962391897522181822222233337084295747937775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-362962391897522181822222233337084295747937775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16073977273896649444967777604245753626145022408311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH4)) = N3.frac (16073977273896649444967777604245753626145022408311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16073977273896649444967777604245753626145022408311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16073977273896649444967777604245753626145022408311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH4)) = q11EdgeS003G018082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 3 2 q11EdgeS003G018082P08AtanH4 q11EdgeS003G018082P08AtanH3 q11EdgeS003G018082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7357dbf7850779c : q11EdgeS003G018082P08AtanH2 = N3.frac (19432496866847446893575167623711328268736042819758920835954933649627052451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanH2_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 2 4 = q11EdgeS003G018082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH2 = N3.frac (19432496866847446893575167623711328268736042819758920835954933649627052451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7357dbf7850779c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH3 = N3.frac (16073977273896649444967777604245753626145022408311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8503e8642866797c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-245688041820633009129 : Int) * (16073977273896649444967777604245753626145022408311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-564169142956146368220976892155081073256009174577540676546912918353017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH3) = N3.frac (-564169142956146368220976892155081073256009174577540676546912918353017) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-564169142956146368220976892155081073256009174577540676546912918353017 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19432496866847446893575167623711328268736042819758920835954933649627052451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH3)) = N3.frac (19432496866847446893575167623711328268736042819758920835954933649627052451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19432496866847446893575167623711328268736042819758920835954933649627052451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19432496866847446893575167623711328268736042819758920835954933649627052451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH3)) = q11EdgeS003G018082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 2 3 q11EdgeS003G018082P08AtanH3 q11EdgeS003G018082P08AtanH2 q11EdgeS003G018082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6b7741461363b5e8 : q11EdgeS003G018082P08AtanH1 = N3.frac (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanH1_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 1 5 = q11EdgeS003G018082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH1 = N3.frac (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b7741461363b5e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH2 = N3.frac (19432496866847446893575167623711328268736042819758920835954933649627052451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7357dbf7850779c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-245688041820633009129 : Int) * (19432496866847446893575167623711328268736042819758920835954933649627052451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-4774332102901335451864903203781874615850483594497066145058407396613244274417424712466844825179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH2) = N3.frac (-4774332102901335451864903203781874615850483594497066145058407396613244274417424712466844825179) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-4774332102901335451864903203781874615850483594497066145058407396613244274417424712466844825179 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH2)) = N3.frac (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH2)) = q11EdgeS003G018082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 1 4 q11EdgeS003G018082P08AtanH2 q11EdgeS003G018082P08AtanH1 q11EdgeS003G018082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3fb97587c9fb05f7 : q11EdgeS003G018082P08AtanH0 = N3.frac (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanH0_exact : hsum (-q11EdgeS003G018082P08AtanDown ^ 2) 0 6 = q11EdgeS003G018082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge8 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (-245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P08AtanH0 = N3.frac (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3fb97587c9fb05f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P08AtanH1 = N3.frac (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b7741461363b5e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-245688041820633009129 : Int) * (117464963979341350525370599129714020679301197278832411148652113208032245185111977977125514247036143 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-9619912327538522579489703324089794150884601931889046690093201833734859592884703724651824841553863038710897899903983149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH1) = N3.frac (-9619912327538522579489703324089794150884601931889046690093201833734859592884703724651824841553863038710897899903983149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-9619912327538522579489703324089794150884601931889046690093201833734859592884703724651824841553863038710897899903983149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH1)) = N3.frac (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P08AtanDown ^ 2)) * q11EdgeS003G018082P08AtanH1)) = q11EdgeS003G018082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P08AtanDown ^ 2) 0 5 q11EdgeS003G018082P08AtanH1 q11EdgeS003G018082P08AtanH0 q11EdgeS003G018082P08AtanH1_exact hBridge33
theorem q11EdgeS003G018082P08AtanP0_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_581faec409a7acbc : q11EdgeS003G018082P08AtanP1 = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP1_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP1 = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_581faec409a7acbc
  have hBridge2 : q11EdgeS003G018082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP0 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245688041820633009129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (245688041820633009129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP0 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 0 q11EdgeS003G018082P08AtanP0 q11EdgeS003G018082P08AtanP1 q11EdgeS003G018082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a444b1bc131ace6 : q11EdgeS003G018082P08AtanP2 = N3.frac (60362613893657114459116788250117397338641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP2_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP2 = N3.frac (60362613893657114459116788250117397338641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a444b1bc131ace6
  have hBridge2 : q11EdgeS003G018082P08AtanP1 = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_581faec409a7acbc
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245688041820633009129 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60362613893657114459116788250117397338641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP1 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (60362613893657114459116788250117397338641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60362613893657114459116788250117397338641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60362613893657114459116788250117397338641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP1 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 1 q11EdgeS003G018082P08AtanP1 q11EdgeS003G018082P08AtanP2 q11EdgeS003G018082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb982b4d0f6b7654 : q11EdgeS003G018082P08AtanP3 = N3.frac (14830372406707552255616999340507346561485070957803700057453689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP3_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP3 = N3.frac (14830372406707552255616999340507346561485070957803700057453689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb982b4d0f6b7654
  have hBridge2 : q11EdgeS003G018082P08AtanP2 = N3.frac (60362613893657114459116788250117397338641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a444b1bc131ace6
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60362613893657114459116788250117397338641 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14830372406707552255616999340507346561485070957803700057453689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP2 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (14830372406707552255616999340507346561485070957803700057453689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14830372406707552255616999340507346561485070957803700057453689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14830372406707552255616999340507346561485070957803700057453689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP2 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 2 q11EdgeS003G018082P08AtanP2 q11EdgeS003G018082P08AtanP3 q11EdgeS003G018082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66b8e0384921d64d : q11EdgeS003G018082P08AtanP4 = N3.frac (3643645156074726908207780245284531484125505444651529724779920861671619989631726881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP4_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP4 = N3.frac (3643645156074726908207780245284531484125505444651529724779920861671619989631726881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66b8e0384921d64d
  have hBridge2 : q11EdgeS003G018082P08AtanP3 = N3.frac (14830372406707552255616999340507346561485070957803700057453689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb982b4d0f6b7654
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14830372406707552255616999340507346561485070957803700057453689 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3643645156074726908207780245284531484125505444651529724779920861671619989631726881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP3 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (3643645156074726908207780245284531484125505444651529724779920861671619989631726881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3643645156074726908207780245284531484125505444651529724779920861671619989631726881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3643645156074726908207780245284531484125505444651529724779920861671619989631726881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP3 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 3 q11EdgeS003G018082P08AtanP3 q11EdgeS003G018082P08AtanP4 q11EdgeS003G018082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7056fc6c392c0a55 : q11EdgeS003G018082P08AtanP5 = N3.frac (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP5_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP5 = N3.frac (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7056fc6c392c0a55
  have hBridge2 : q11EdgeS003G018082P08AtanP4 = N3.frac (3643645156074726908207780245284531484125505444651529724779920861671619989631726881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66b8e0384921d64d
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3643645156074726908207780245284531484125505444651529724779920861671619989631726881 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP4 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP4 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 4 q11EdgeS003G018082P08AtanP4 q11EdgeS003G018082P08AtanP5 q11EdgeS003G018082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7481d1def6817b1c : q11EdgeS003G018082P08AtanP6 = N3.frac (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanP6_exact : (q11EdgeS003G018082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P08AtanP6 = N3.frac (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7481d1def6817b1c
  have hBridge2 : q11EdgeS003G018082P08AtanP5 = N3.frac (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7056fc6c392c0a55
  have hBridge3 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15674439123 : Int) * (15674439123 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (245688041820633009129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P08AtanDown ^ 2) = (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanDown) := pow_two q11EdgeS003G018082P08AtanDown
  have hBridge10 : (q11EdgeS003G018082P08AtanDown ^ 2) = N3.frac (245688041820633009129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (895200043485234392315464346091913298995024815446122093876905909498267954541123361991601931883707696649 : Int) * (245688041820633009129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P08AtanP5 * (q11EdgeS003G018082P08AtanDown ^ 2)) = N3.frac (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P08AtanP5 * (q11EdgeS003G018082P08AtanDown ^ 2)) = q11EdgeS003G018082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P08AtanDown ^ 2) 5 q11EdgeS003G018082P08AtanP5 q11EdgeS003G018082P08AtanP6 q11EdgeS003G018082P08AtanP5_exact hBridge19
def q11EdgeS003G018082P08AtanSeries : QI := ⟨((34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579 : Rat) / (715 * 2 ^ 520)), ((34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS003G018082P08AtanShifted : QI := ⟨((60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923 : Rat) / (68187713623046875 * 2 ^ 520)), ((60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G018082P08AtanPositive : QI := ⟨((306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Rat) / (68187713623046875 * 2 ^ 520)), ((306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS003G018082P08AtanValue : QI := ⟨((721039280045 : Rat) / 549755813888), ((360519640023 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_24499e391c5b56e6 : q11EdgeS003G018082P08AtanSeries.lo = N3.frac (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f53684d11d749191 : q11EdgeS003G018082P08AtanSeries.hi = N3.frac (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanSeries_exact : atser q11EdgeS003G018082P08AtanRatio = q11EdgeS003G018082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P08AtanRatio q11EdgeS003G018082P08AtanDown q11EdgeS003G018082P08AtanUp q11EdgeS003G018082P08AtanH0 q11EdgeS003G018082P08AtanP6 q11EdgeS003G018082P08AtanSeries
    q11EdgeS003G018082P08AtanDown_exact q11EdgeS003G018082P08AtanUp_exact q11EdgeS003G018082P08AtanH0_exact q11EdgeS003G018082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08AtanDown = N3.frac (15674439123) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P08AtanUp = N3.frac (3918609781) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082P08AtanH0 = N3.frac (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3fb97587c9fb05f7
  have hBridge7 : q11EdgeS003G018082P08AtanP6 = N3.frac (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7481d1def6817b1c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15674439123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15674439123 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (15674439123 : Int) * (142014123382452433908496064756841563293982934003675404158996171407901884351333381000905842605566026865935963560601208152531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (2225991731564461521741902519516178881607686851241536780742606501523231287421961424376463437775964389067095743246989958467098457870313 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) = N3.frac (2225991731564461521741902519516178881607686851241536780742606501523231287421961424376463437775964389067095743246989958467098457870313) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15674439123 : Int) * (219939945721632755731511441242389404546254017420604984191014160518088268875851826895684382023493023595171808999526379708721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) = N3.frac (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat)) = N3.frac (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((2225991731564461521741902519516178881607686851241536780742606501523231287421961424376463437775964389067095743246989958467098457870313 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) - ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat))) = N3.frac (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((2225991731564461521741902519516178881607686851241536780742606501523231287421961424376463437775964389067095743246989958467098457870313 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3447435289929656933876305418531824208620478033753454310532428862671724710834995105444738917449116954157723116888859774576929786691683 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34983765420980405345420871587855885590079011990511432994800575482635199789843603358391060606299501505196746080099953917793013471967470057558670716792614032709 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) + ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat))) = N3.frac (34983765420980405345420871587855885590079011990511432994800575482635199789843603358391060606299501505196746080099953917793013471967470057558670716792614032709) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3918609781 : Int) * 1099511627776 - (15674439123 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082P08AtanUp - q11EdgeS003G018082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((34983765420980405345420871587855885590079011990511432994800575482635199789843603358391060606299501505196746080099953917793013471967470057558670716792614032709 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) + ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P08AtanUp - q11EdgeS003G018082P08AtanDown)) = N3.frac (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082P08AtanSeries.lo = N3.frac (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24499e391c5b56e6
  have hBridge52 : q11EdgeS003G018082P08AtanSeries.hi = N3.frac (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53684d11d749191
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) - ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat))) = q11EdgeS003G018082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanH0) + ((q11EdgeS003G018082P08AtanDown * q11EdgeS003G018082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P08AtanUp - q11EdgeS003G018082P08AtanDown)) = q11EdgeS003G018082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea39827df6936e0e : q11EdgeS003G018082P08AtanShifted.lo = N3.frac (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6797f6028d5e6f51 : q11EdgeS003G018082P08AtanShifted.hi = N3.frac (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanShifted_exact : atanS q11EdgeS003G018082P08AtanReduced = q11EdgeS003G018082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P08AtanReduced q11EdgeS003G018082P08AtanRatio q11EdgeS003G018082P08AtanIndex q11EdgeS003G018082P08AtanSeries q11EdgeS003G018082P08AtanShifted
    q11EdgeS003G018082P08AtanIndex_exact q11EdgeS003G018082P08AtanRatio_exact q11EdgeS003G018082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P08AtanSeries.lo = N3.frac (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24499e391c5b56e6
  have hBridge9 : q11EdgeS003G018082P08AtanSeries.hi = N3.frac (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f53684d11d749191
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (34983765420980405345420492369973993327816285596915394494137627230051486909869444791216166716581309655735147158819034514928056122424612282983467254516077947579 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P08AtanSeries.lo) = N3.frac (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (34983765423212455558896806033293727609381125899121680666806029855499497015975744151647193024685520368887142839479230173544819207337715360169361840786611508549 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P08AtanSeries.hi) = N3.frac (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P08AtanShifted.lo = N3.frac (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea39827df6936e0e
  have hBridge21 : q11EdgeS003G018082P08AtanShifted.hi = N3.frac (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6797f6028d5e6f51
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P08AtanSeries.lo) = q11EdgeS003G018082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P08AtanSeries.hi) = q11EdgeS003G018082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f1455824c9fb6464 : q11EdgeS003G018082P08AtanPositive.lo = N3.frac (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11e4fd744e0c2636 : q11EdgeS003G018082P08AtanPositive.hi = N3.frac (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P08AtanPositive_exact : atanP q11EdgeS003G018082P08AtanMagnitude = q11EdgeS003G018082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P08AtanMagnitude q11EdgeS003G018082P08AtanReduced q11EdgeS003G018082P08AtanShifted q11EdgeS003G018082P08AtanPositive
    q11EdgeS003G018082P08AtanReduced_exact q11EdgeS003G018082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08AtanMagnitude = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (5661612964643931787351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4160147637293931787350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P08AtanShifted.lo = N3.frac (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea39827df6936e0e
  have hBridge24 : q11EdgeS003G018082P08AtanShifted.hi = N3.frac (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6797f6028d5e6f51
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (60672937991061620016308903999318923740508752558548906560056136837686826390833289731632758749903178892870522857649463378515000346791463087900984096549051903495794839417765941 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P08AtanShifted.hi) = N3.frac (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (60672937990848755119688664360960510022497192178228406918350046972474340746128152408849413557543871146896971505746202607199851998216060647764795893911347916250617529406078923 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P08AtanShifted.lo) = N3.frac (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P08AtanPositive.lo = N3.frac (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1455824c9fb6464
  have hBridge46 : q11EdgeS003G018082P08AtanPositive.hi = N3.frac (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e4fd744e0c2636
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P08AtanShifted.hi) = q11EdgeS003G018082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P08AtanShifted.lo) = q11EdgeS003G018082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P08AtanValue_exact : atanI q11EdgeS003G018082P08AtanArgument = q11EdgeS003G018082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P08AtanArgument q11EdgeS003G018082P08AtanMagnitude q11EdgeS003G018082P08AtanPositive q11EdgeS003G018082P08AtanValue
    q11EdgeS003G018082P08AtanMagnitude_exact q11EdgeS003G018082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08AtanArgument = N3.frac (5661612964643931787351) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (5661612964643931787351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5661612964643931787351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P08AtanPositive.lo = N3.frac (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1455824c9fb6464
  have hBridge10 : q11EdgeS003G018082P08AtanPositive.hi = N3.frac (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11e4fd744e0c2636
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1442078560090 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 156790963996701302007904803748660364176255322030518645578955973153234079136143507229864649713115435401860994565709172286979590731895076230888710151921397690046939637538095104 rfl
  have hInt13 : (306967902936882775697547740887433432718688593694338816581019773109497572881939752373265748356444239384695775967713284151806098311299522553481615458667058321003965791251218379 : Int) * 1099511627776 < ((1442078560090 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77256464467872841698038259574512975207234584261560486869099359665639487306790723444289161888186711834427403349411372790179443111135729372424279570718986309953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P08AtanPositive.lo) = N3.frac (1442078560090) 1099511627776 := root129_rdn_cert (1442078560090 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1442078560092 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156790965798106149219972941505440041742858425009060534437165324729954939783321428061242666662963881165965028146390056680066520522524520525516737947527895168465351245134036991 rfl
  have hInt17 : (306967902937095640595338217668114717155229869391275182919643312506170454188885166360143461381018218284040096377623055659302688649450527719003598830519916336265708049876107317 : Int) * 1099511627776 ≤ (1442078560092 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77256462666467994485970121817733297640631481283018598010890008088918626659612802612911144938338266070323369768730488397092513320506285077796251775112488831534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS003G018082P08AtanPositive.hi) = N3.frac (1442078560092) 1099511627776 := root129_rup_cert (1442078560092 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P08AtanValue.lo = N3.frac (721039280045) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G018082P08AtanValue.hi = N3.frac (360519640023) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442078560090 : Int) * 549755813888 = (721039280045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P08AtanPositive.lo) = q11EdgeS003G018082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1442078560092 : Int) * 274877906944 = (360519640023 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P08AtanPositive.hi) = q11EdgeS003G018082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P08 : EV := ⟨⟨((-156350050691 : Rat) / 274877906944), ((-625400202741 : Rat) / 1099511627776)⟩, ⟨((155257234395 : Rat) / 1099511627776), ((77628617207 : Rat) / 549755813888)⟩, ⟨((721039280045 : Rat) / 549755813888), ((360519640023 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G018082P08AtU_exact : edge q11EdgeS003G018082P08U q11EdgeS003G018082Y = q11EdgeS003G018082P08 := by
  refine q11Edge082_exact q11EdgeS003G018082P08U q11EdgeS003G018082Y q11EdgeS003G018082P08LogArgument q11EdgeS003G018082P08AtanArgument q11EdgeS003G018082P08LogValue q11EdgeS003G018082P08AtanValue q11EdgeS003G018082P08
    q11EdgeS003G018082P08LogArgument_exact q11EdgeS003G018082P08AtanArgument_exact q11EdgeS003G018082P08LogValue_exact q11EdgeS003G018082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P08U = N3.frac (5661612964643931787351) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (5661612964643931787351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5661612964643931787351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P08LogValue.lo = N3.frac (155257234395) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G018082P08LogValue.hi = N3.frac (77628617207) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (155257234395 : Int) * (1099511627776 : Int) = (155257234395 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) = N3.frac (155257234395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (77628617207 : Int) * (549755813888 : Int) = (77628617207 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) = N3.frac (77628617207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P08AtanValue.lo = N3.frac (721039280045) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G018082P08AtanValue.hi = N3.frac (360519640023) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((155257234395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944254393381 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) - (1 : Rat)) = N3.frac (-944254393381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5661612964643931787351 : Int) * (-944254393381 : Int) * (5592092451983469093164542853120000 : Int) = (-5346002915487860810527861593923731 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) - (1 : Rat))) = N3.frac (-5346002915487860810527861593923731) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (721039280045 : Int) * (4368822228112085229034799104 : Int) = (1691586685382772262079296875 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.lo) = N3.frac (1691586685382772262079296875) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5346002915487860810527861593923731 : Int) * 4368822228112085229034799104 + (1691586685382772262079296875 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (-3180771958197912315066361593923731 : Int) * 5592092451983469093164542853120000 * 4368822228112085229034799104 := rfl
  have hBridge57 : ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.lo)) = N3.frac (-3180771958197912315066361593923731) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((77628617207 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-472127196681 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) - (1 : Rat)) = N3.frac (-472127196681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5661612964643931787351 : Int) * (-472127196681 : Int) * (2796046225991734546582271426560000 : Int) = (-2673001457690145082099813444982031 : Int) * 5085978456903348245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2673001457690145082099813444982031) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (360519640023 : Int) * (2184411114056042614517399552 : Int) = (845793342692559150826640625 : Int) * 1017195691380669649 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.hi) = N3.frac (845793342692559150826640625) (2184411114056042614517399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2673001457690145082099813444982031 : Int) * 2184411114056042614517399552 + (845793342692559150826640625 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (-1590385979043669369041713444982031 : Int) * 2796046225991734546582271426560000 * 2184411114056042614517399552 := rfl
  have hBridge77 : ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.hi)) = N3.frac (-1590385979043669369041713444982031) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-625400202764 : Int) * 5592092451983469093164542853120000 ≤ (-3180771958197912315066361593923731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3053907737700501159723687418527744 rfl
  have hInt80 : (-3180771958197912315066361593923731 : Int) * 1099511627776 < ((-625400202764 : Int)+1) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2538184714282967933440855434592255 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.lo))) = N3.frac (-625400202764) 1099511627776 := root129_rdn_cert (-625400202764 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-625400202741 : Int)-1) * 2796046225991734546582271426560000 < (-1590385979043669369041713444982031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802403705792782217160039747026943 rfl
  have hInt84 : (-1590385979043669369041713444982031 : Int) * 1099511627776 ≤ (-625400202741 : Int) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993642520198952329422231679533056 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.hi))) = N3.frac (-625400202741) 1099511627776 := root129_rup_cert (-625400202741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P08.g.lo = N3.frac (-156350050691) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-625400202764 : Int) * 274877906944 = (-156350050691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.lo))) = q11EdgeS003G018082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P08.g.hi = N3.frac (-625400202741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-625400202741 : Int) * 1099511627776 = (-625400202741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P08AtanValue.hi))) = q11EdgeS003G018082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P08.l.lo = N3.frac (155257234395) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (155257234395 : Int) * 1099511627776 = (155257234395 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.lo) = q11EdgeS003G018082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P08.l.hi = N3.frac (77628617207) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (77628617207 : Int) * 549755813888 = (77628617207 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P08LogValue.hi) = q11EdgeS003G018082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P08.a.lo = N3.frac (721039280045) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (721039280045 : Int) * 549755813888 = (721039280045 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G018082P08AtanValue.lo = q11EdgeS003G018082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P08.a.hi = N3.frac (360519640023) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (360519640023 : Int) * 274877906944 = (360519640023 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G018082P08AtanValue.hi = q11EdgeS003G018082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P08_exact : edge (q11EdgeS003G018082X - pinnedEdge 8) q11EdgeS003G018082Y = q11EdgeS003G018082P08 := by
  rw [q11EdgeS003G018082P08U_exact]
  exact q11EdgeS003G018082P08AtU_exact

end Li2Lean.P0.Q11Data
end
