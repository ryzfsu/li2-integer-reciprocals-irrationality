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
def q11EdgeS003G018082P00U : Rat := ((10747591421547280032351 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082P00LogArgument : Rat := ((117765119493750926260482435555352111606587201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082P00AtanArgument : Rat := ((3582530473849093344117 : Rat) / 500488442450000000000)
theorem q11EdgeS003G018082P00U_exact : q11EdgeS003G018082X - pinnedEdge 0 = q11EdgeS003G018082P00U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (8 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (10747591421547280032351 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 0) = N3.frac (10747591421547280032351) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P00U = N3.frac (10747591421547280032351) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10747591421547280032351 : Int) * 5085978456903348245000 = (10747591421547280032351 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 0) = q11EdgeS003G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P00LogArgument_exact : q11EdgeS003G018082P00U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P00LogArgument := by
  have hBridge1 : q11EdgeS003G018082P00U = N3.frac (10747591421547280032351) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10747591421547280032351 : Int) * (10747591421547280032351 : Int) * (25867176864084963361486857491744580025000000 : Int) = (115510721364516683602459935555352111606587201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082P00U * q11EdgeS003G018082P00U) = N3.frac (115510721364516683602459935555352111606587201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00U ^ 2) = (q11EdgeS003G018082P00U * q11EdgeS003G018082P00U) := pow_two q11EdgeS003G018082P00U
  have hBridge8 : (q11EdgeS003G018082P00U ^ 2) = N3.frac (115510721364516683602459935555352111606587201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115510721364516683602459935555352111606587201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P00U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P00LogArgument = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 = (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P00U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P00AtanArgument_exact : q11EdgeS003G018082P00U / q11EdgeS003G018082Y = q11EdgeS003G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P00U = N3.frac (10747591421547280032351) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10747591421547280032351 : Int) * 1017195691380669649 * (500488442450000000000 : Int) = (3582530473849093344117 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P00U / q11EdgeS003G018082Y) = N3.frac (3582530473849093344117) (500488442450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P00AtanArgument = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hInt10 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582530473849093344117 : Int) * 500488442450000000000 = (3582530473849093344117 : Int) * 500488442450000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P00U / q11EdgeS003G018082Y) = q11EdgeS003G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P00LogK : Int := 2
def q11EdgeS003G018082P00LogDown : Rat := ((1251432644835 : Rat) / 1099511627776)
def q11EdgeS003G018082P00LogUp : Rat := ((312858161209 : Rat) / 274877906944)
def q11EdgeS003G018082P00LogY : Rat := ((151921017059 : Rat) / 2350944272611)
theorem q11EdgeS003G018082P00LogK_exact : logRed q11EdgeS003G018082P00LogArgument = q11EdgeS003G018082P00LogK := by
  have hBridge1 : q11EdgeS003G018082P00LogArgument = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12664213568239726824816112966638669200747199 : Int) * 117765119493750926260482435555352111606587201 + (57656180726426975220371122450838284034387182 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P00LogArgument.num = (117765119493750926260482435555352111606587201 : Int) ∧ q11EdgeS003G018082P00LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-12664213568239726824816112966638669200747199) (57656180726426975220371122450838284034387182) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 117765119493750926260482435555352111606587201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (117765119493750926260482435555352111606587201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 117765119493750926260482435555352111606587201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117765119493750926260482435555352111606587201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P00LogArgument / pow2z (2 : Int)) = N3.frac (117765119493750926260482435555352111606587201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (103468707456339853445947429966978320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103468707456339853445947429966978320099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (117765119493750926260482435555352111606587201 : Int) * 3 ≤ (4 : Int) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60579471344106635002342413201856945580238397 rfl
  have hBridge42 : (q11EdgeS003G018082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103468707456339853445947429966978320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103468707456339853445947429966978320099999999 rfl
  have hInt45 : (2 : Int) * 103468707456339853445947429966978320100000000 ≤ (117765119493750926260482435555352111606587201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146357943568573071889552446732099694619761603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 117765119493750926260482435555352111606587201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G018082P00LogDown_exact : rdn (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK) = q11EdgeS003G018082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogArgument = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117765119493750926260482435555352111606587201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK) = N3.frac (117765119493750926260482435555352111606587201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1251432644835 : Int) * 103468707456339853445947429966978320100000000 ≤ (117765119493750926260482435555352111606587201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62961906092506304575602945549274212097694976 rfl
  have hInt18 : (117765119493750926260482435555352111606587201 : Int) * 1099511627776 < ((1251432644835 : Int)+1) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40506801363833548870344484417704108002305023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK)) = N3.frac (1251432644835) 1099511627776 := root129_rdn_cert (1251432644835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P00LogDown = N3.frac (1251432644835) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1251432644835 : Int) * 1099511627776 = (1251432644835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK)) = q11EdgeS003G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P00LogUp_exact : rup (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK) = q11EdgeS003G018082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogArgument = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117765119493750926260482435555352111606587201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (117765119493750926260482435555352111606587201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK) = N3.frac (117765119493750926260482435555352111606587201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1251432644836 : Int)-1) * 103468707456339853445947429966978320100000000 < (117765119493750926260482435555352111606587201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62961906092506304575602945549274212097694975 rfl
  have hInt18 : (117765119493750926260482435555352111606587201 : Int) * 1099511627776 ≤ (1251432644836 : Int) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40506801363833548870344484417704108002305024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK)) = N3.frac (1251432644836) 1099511627776 := root129_rup_cert (1251432644836 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P00LogUp = N3.frac (312858161209) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1251432644836 : Int) * 274877906944 = (312858161209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P00LogArgument / pow2z q11EdgeS003G018082P00LogK)) = q11EdgeS003G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P00LogY_exact : logCoordinate q11EdgeS003G018082P00LogDown = q11EdgeS003G018082P00LogY := by
  have hBridge1 : q11EdgeS003G018082P00LogDown = N3.frac (1251432644835) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1251432644835 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (151921017059 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P00LogDown - (1 : Rat)) = N3.frac (151921017059) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1251432644835 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2350944272611 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P00LogDown + (1 : Rat)) = N3.frac (2350944272611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151921017059 : Int) * 1099511627776 * (2350944272611 : Int) = (151921017059 : Int) * 1099511627776 * (2350944272611 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P00LogDown - (1 : Rat)) / (q11EdgeS003G018082P00LogDown + (1 : Rat))) = N3.frac (151921017059) (2350944272611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P00LogDown = ((q11EdgeS003G018082P00LogDown - (1 : Rat)) / (q11EdgeS003G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P00LogDown = N3.frac (151921017059) (2350944272611) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt23 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (151921017059 : Int) * 2350944272611 = (151921017059 : Int) * 2350944272611 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P00LogDown = q11EdgeS003G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P00LogH0 : Rat := ((2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924 : Rat) / 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495)
def q11EdgeS003G018082P00LogH1 : Rat := ((154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109 : Rat) / 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095)
def q11EdgeS003G018082P00LogH2 : Rat := ((16764356728661989567156856389475673791273419203545949294669827502316054232224 : Rat) / 83571694236792508638694406998566636881735060305382187299669471980104302644695)
def q11EdgeS003G018082P00LogH3 : Rat := ((3034014198778199540640173789124593069692670476987679 : Rat) / 21169108706413589442471568473084947255142802726249413)
def q11EdgeS003G018082P00LogH4 : Rat := ((61004048660965271453415860 : Rat) / 547166958319323924590974779)
def q11EdgeS003G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P00LogP1 : Rat := ((23079995424240969009481 : Rat) / 5526938972922463884757321)
def q11EdgeS003G018082P00LogP2 : Rat := ((532686188782984067048352651293418254267889361 : Rat) / 30547054410409219974706448013109591998763063097041)
def q11EdgeS003G018082P00LogP3 : Rat := ((12294394799667633259816133022094407419535910112243861564144668031641 : Rat) / 168831705528873754825645266663770983599464768293701388484180751474958187161)
def q11EdgeS003G018082P00LogP4 : Rat := ((283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321 : Rat) / 933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681)
def q11EdgeS003G018082P00LogP5 : Rat := ((6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401 : Rat) / 5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601)
def q11EdgeS003G018082P00LogP6 : Rat := ((151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881 : Rat) / 28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921)
theorem q11EdgeS003G018082P00LogH6_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 6 0 = q11EdgeS003G018082P00LogH6 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P00LogH5_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 5 1 = q11EdgeS003G018082P00LogH5 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5526938972922463884757321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH6)) = q11EdgeS003G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 5 0 q11EdgeS003G018082P00LogH6 q11EdgeS003G018082P00LogH5 q11EdgeS003G018082P00LogH6_exact hBridge32
theorem q11EdgeS003G018082P00LogH4_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 4 2 = q11EdgeS003G018082P00LogH4 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH4 = N3.frac (61004048660965271453415860) (547166958319323924590974779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796328702147102732330531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (1 : Int) * (60796328702147102732330531 : Int) = (23079995424240969009481 : Int) * 5526938972922463884757321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH5) = N3.frac (23079995424240969009481) (60796328702147102732330531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60796328702147102732330531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (547166958319323924590974779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60796328702147102732330531 + (23079995424240969009481 : Int) * 9) * (547166958319323924590974779 : Int) = (61004048660965271453415860 : Int) * 9 * 60796328702147102732330531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH5)) = N3.frac (61004048660965271453415860) (547166958319323924590974779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (547166958319323924590974779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (547166958319323924590974779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61004048660965271453415860 : Int) * 547166958319323924590974779 = (61004048660965271453415860 : Int) * 547166958319323924590974779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH5)) = q11EdgeS003G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 4 1 q11EdgeS003G018082P00LogH5 q11EdgeS003G018082P00LogH4 q11EdgeS003G018082P00LogH5_exact hBridge32
theorem q11EdgeS003G018082P00LogH3_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 3 3 = q11EdgeS003G018082P00LogH3 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH3 = N3.frac (3034014198778199540640173789124593069692670476987679) (21169108706413589442471568473084947255142802726249413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH4 = N3.frac (61004048660965271453415860) (547166958319323924590974779) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (547166958319323924590974779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3024158386630512777495938353297849607877543246607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (61004048660965271453415860 : Int) * (3024158386630512777495938353297849607877543246607059 : Int) = (1407973163955251877747919403820494545018175768660 : Int) * 5526938972922463884757321 * 547166958319323924590974779 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH4) = N3.frac (1407973163955251877747919403820494545018175768660) (3024158386630512777495938353297849607877543246607059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3024158386630512777495938353297849607877543246607059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21169108706413589442471568473084947255142802726249413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3024158386630512777495938353297849607877543246607059 + (1407973163955251877747919403820494545018175768660 : Int) * 7) * (21169108706413589442471568473084947255142802726249413 : Int) = (3034014198778199540640173789124593069692670476987679 : Int) * 7 * 3024158386630512777495938353297849607877543246607059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH4)) = N3.frac (3034014198778199540640173789124593069692670476987679) (21169108706413589442471568473084947255142802726249413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21169108706413589442471568473084947255142802726249413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21169108706413589442471568473084947255142802726249413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3034014198778199540640173789124593069692670476987679 : Int) * 21169108706413589442471568473084947255142802726249413 = (3034014198778199540640173789124593069692670476987679 : Int) * 21169108706413589442471568473084947255142802726249413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH4)) = q11EdgeS003G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 3 2 q11EdgeS003G018082P00LogH4 q11EdgeS003G018082P00LogH3 q11EdgeS003G018082P00LogH4_exact hBridge32
theorem q11EdgeS003G018082P00LogH2_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 2 4 = q11EdgeS003G018082P00LogH2 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH2 = N3.frac (16764356728661989567156856389475673791273419203545949294669827502316054232224) (83571694236792508638694406998566636881735060305382187299669471980104302644695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH3 = N3.frac (3034014198778199540640173789124593069692670476987679) (21169108706413589442471568473084947255142802726249413) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21169108706413589442471568473084947255142802726249413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16714338847358501727738881399713327376347012061076437459933894396020860528939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (3034014198778199540640173789124593069692670476987679 : Int) * (16714338847358501727738881399713327376347012061076437459933894396020860528939 : Int) = (10003576260697567883594997952469282985281428493902366947186621259038740657 : Int) * 5526938972922463884757321 * 21169108706413589442471568473084947255142802726249413 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH3) = N3.frac (10003576260697567883594997952469282985281428493902366947186621259038740657) (16714338847358501727738881399713327376347012061076437459933894396020860528939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16714338847358501727738881399713327376347012061076437459933894396020860528939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83571694236792508638694406998566636881735060305382187299669471980104302644695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16714338847358501727738881399713327376347012061076437459933894396020860528939 + (10003576260697567883594997952469282985281428493902366947186621259038740657 : Int) * 5) * (83571694236792508638694406998566636881735060305382187299669471980104302644695 : Int) = (16764356728661989567156856389475673791273419203545949294669827502316054232224 : Int) * 5 * 16714338847358501727738881399713327376347012061076437459933894396020860528939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH3)) = N3.frac (16764356728661989567156856389475673791273419203545949294669827502316054232224) (83571694236792508638694406998566636881735060305382187299669471980104302644695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83571694236792508638694406998566636881735060305382187299669471980104302644695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83571694236792508638694406998566636881735060305382187299669471980104302644695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16764356728661989567156856389475673791273419203545949294669827502316054232224 : Int) * 83571694236792508638694406998566636881735060305382187299669471980104302644695 = (16764356728661989567156856389475673791273419203545949294669827502316054232224 : Int) * 83571694236792508638694406998566636881735060305382187299669471980104302644695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH3)) = q11EdgeS003G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 2 3 q11EdgeS003G018082P00LogH3 q11EdgeS003G018082P00LogH2 q11EdgeS003G018082P00LogH3_exact hBridge32
theorem q11EdgeS003G018082P00LogH1_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 1 5 = q11EdgeS003G018082P00LogH1 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH1 = N3.frac (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109) (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH2 = N3.frac (16764356728661989567156856389475673791273419203545949294669827502316054232224) (83571694236792508638694406998566636881735060305382187299669471980104302644695) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83571694236792508638694406998566636881735060305382187299669471980104302644695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (16764356728661989567156856389475673791273419203545949294669827502316054232224 : Int) * (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) = (386921276587862019288207803267776256475436965417102462061838197668730320007635985164719295231715744 : Int) * 5526938972922463884757321 * 83571694236792508638694406998566636881735060305382187299669471980104302644695 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH2) = N3.frac (386921276587862019288207803267776256475436965417102462061838197668730320007635985164719295231715744) (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 + (386921276587862019288207803267776256475436965417102462061838197668730320007635985164719295231715744 : Int) * 3) * (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) = (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109 : Int) * 3 * 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH2)) = N3.frac (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109) (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109 : Int) * 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 = (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109 : Int) * 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH2)) = q11EdgeS003G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 1 4 q11EdgeS003G018082P00LogH2 q11EdgeS003G018082P00LogH1 q11EdgeS003G018082P00LogH2_exact hBridge32
theorem q11EdgeS003G018082P00LogH0_exact : hsum (q11EdgeS003G018082P00LogY ^ 2) 0 6 = q11EdgeS003G018082P00LogH0 := by
  have hBridge1 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt2 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge6 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge8 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P00LogH0 = N3.frac (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924) (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P00LogH1 = N3.frac (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109) (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095) := rfl
  have hInt19 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23079995424240969009481 : Int) * (154352139246750589350711346973555452364599873323380932041840572734969195459613180813738516721419403109 : Int) * (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) = (3562446667536808491189283894258229989788180020351736094478168574052793093648897052152120032983005630471429962399549981876429 : Int) * 5526938972922463884757321 * 461895653910488181994269417510863028324373309073891488739336203611901395418816634485721392278563062095 := rfl
  have hBridge23 : ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH1) = N3.frac (3562446667536808491189283894258229989788180020351736094478168574052793093648897052152120032983005630471429962399549981876429) (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 + (3562446667536808491189283894258229989788180020351736094478168574052793093648897052152120032983005630471429962399549981876429 : Int) * 1) * (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) = (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924 : Int) * 1 * 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH1)) = N3.frac (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924) (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924 : Int) * 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 = (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924 : Int) * 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P00LogY ^ 2) * q11EdgeS003G018082P00LogH1)) = q11EdgeS003G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 0 5 q11EdgeS003G018082P00LogH1 q11EdgeS003G018082P00LogH0 q11EdgeS003G018082P00LogH1_exact hBridge32
theorem q11EdgeS003G018082P00LogP0_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P00LogP0 := by
  have hBridge1 : q11EdgeS003G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P00LogP1_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P00LogP1 := by
  have hBridge1 : q11EdgeS003G018082P00LogP1 = N3.frac (23079995424240969009481) (5526938972922463884757321) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23079995424240969009481 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 1 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP0 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23079995424240969009481 : Int) * 5526938972922463884757321 = (23079995424240969009481 : Int) * 5526938972922463884757321 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP0 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 0 q11EdgeS003G018082P00LogP0 q11EdgeS003G018082P00LogP1 q11EdgeS003G018082P00LogP0_exact hBridge19
theorem q11EdgeS003G018082P00LogP2_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P00LogP2 := by
  have hBridge1 : q11EdgeS003G018082P00LogP2 = N3.frac (532686188782984067048352651293418254267889361) (30547054410409219974706448013109591998763063097041) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP1 = N3.frac (23079995424240969009481) (5526938972922463884757321) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30547054410409219974706448013109591998763063097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23079995424240969009481 : Int) * (23079995424240969009481 : Int) * (30547054410409219974706448013109591998763063097041 : Int) = (532686188782984067048352651293418254267889361 : Int) * 5526938972922463884757321 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP1 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (532686188782984067048352651293418254267889361) (30547054410409219974706448013109591998763063097041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30547054410409219974706448013109591998763063097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30547054410409219974706448013109591998763063097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (532686188782984067048352651293418254267889361 : Int) * 30547054410409219974706448013109591998763063097041 = (532686188782984067048352651293418254267889361 : Int) * 30547054410409219974706448013109591998763063097041 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP1 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 1 q11EdgeS003G018082P00LogP1 q11EdgeS003G018082P00LogP2 q11EdgeS003G018082P00LogP1_exact hBridge19
theorem q11EdgeS003G018082P00LogP3_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P00LogP3 := by
  have hBridge1 : q11EdgeS003G018082P00LogP3 = N3.frac (12294394799667633259816133022094407419535910112243861564144668031641) (168831705528873754825645266663770983599464768293701388484180751474958187161) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP2 = N3.frac (532686188782984067048352651293418254267889361) (30547054410409219974706448013109591998763063097041) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (30547054410409219974706448013109591998763063097041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168831705528873754825645266663770983599464768293701388484180751474958187161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (532686188782984067048352651293418254267889361 : Int) * (23079995424240969009481 : Int) * (168831705528873754825645266663770983599464768293701388484180751474958187161 : Int) = (12294394799667633259816133022094407419535910112243861564144668031641 : Int) * 30547054410409219974706448013109591998763063097041 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP2 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (12294394799667633259816133022094407419535910112243861564144668031641) (168831705528873754825645266663770983599464768293701388484180751474958187161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168831705528873754825645266663770983599464768293701388484180751474958187161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168831705528873754825645266663770983599464768293701388484180751474958187161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12294394799667633259816133022094407419535910112243861564144668031641 : Int) * 168831705528873754825645266663770983599464768293701388484180751474958187161 = (12294394799667633259816133022094407419535910112243861564144668031641 : Int) * 168831705528873754825645266663770983599464768293701388484180751474958187161 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP2 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 2 q11EdgeS003G018082P00LogP2 q11EdgeS003G018082P00LogP3 q11EdgeS003G018082P00LogP2_exact hBridge19
theorem q11EdgeS003G018082P00LogP4_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P00LogP4 := by
  have hBridge1 : q11EdgeS003G018082P00LogP4 = N3.frac (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321) (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP3 = N3.frac (12294394799667633259816133022094407419535910112243861564144668031641) (168831705528873754825645266663770983599464768293701388484180751474958187161) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (168831705528873754825645266663770983599464768293701388484180751474958187161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12294394799667633259816133022094407419535910112243861564144668031641 : Int) * (23079995424240969009481 : Int) * (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 : Int) = (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321 : Int) * 168831705528873754825645266663770983599464768293701388484180751474958187161 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP3 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321) (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321 : Int) * 933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 = (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321 : Int) * 933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP3 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 3 q11EdgeS003G018082P00LogP3 q11EdgeS003G018082P00LogP4 q11EdgeS003G018082P00LogP3_exact hBridge19
theorem q11EdgeS003G018082P00LogP5_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P00LogP5 := by
  have hBridge1 : q11EdgeS003G018082P00LogP5 = N3.frac (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401) (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP4 = N3.frac (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321) (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (283754575720140940494510820245947678833398278038218876741005675495707795211356097736988321 : Int) * (23079995424240969009481 : Int) * (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 : Int) = (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401 : Int) * 933122533152501377766200843456288946109845068836144421695628694165457364482457847445901802582955681 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP4 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401) (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401 : Int) * 5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 = (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401 : Int) * 5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP4 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 4 q11EdgeS003G018082P00LogP4 q11EdgeS003G018082P00LogP5 q11EdgeS003G018082P00LogP4_exact hBridge19
theorem q11EdgeS003G018082P00LogP6_exact : (q11EdgeS003G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P00LogP6 := by
  have hBridge1 : q11EdgeS003G018082P00LogP6 = N3.frac (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881) (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921) := rfl
  have hBridge2 : q11EdgeS003G018082P00LogP5 = N3.frac (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401) (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601) := rfl
  have hBridge3 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hInt4 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge8 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge10 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge9.trans hBridge8
  have hInt11 : (5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6549054309228290470295349803087637016690556768464206464972871662188721412119227869683278078135894605367435271401 : Int) * (23079995424240969009481 : Int) * (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 : Int) = (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881 : Int) * 5157311294992693720946158221256980924637351778254423860283663672022876564587176044766955386929233532446552260729051583290601 * 5526938972922463884757321 := rfl
  have hBridge15 : (q11EdgeS003G018082P00LogP5 * (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881) (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881 : Int) * 28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 = (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881 : Int) * 28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 := rfl
  have hBridge19 : (q11EdgeS003G018082P00LogP5 * (q11EdgeS003G018082P00LogY ^ 2)) = q11EdgeS003G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00LogY ^ 2) 5 q11EdgeS003G018082P00LogP5 q11EdgeS003G018082P00LogP6 q11EdgeS003G018082P00LogP5_exact hBridge19
def q11EdgeS003G018082P00LogPositive : QI := ⟨((1666548757885 : Rat) / 1099511627776), ((1666548757887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P00LogPositive_exact : logPos q11EdgeS003G018082P00LogArgument q11EdgeS003G018082P00LogK = q11EdgeS003G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P00LogArgument q11EdgeS003G018082P00LogK q11EdgeS003G018082P00LogDown q11EdgeS003G018082P00LogUp q11EdgeS003G018082P00LogY q11EdgeS003G018082P00LogH0 q11EdgeS003G018082P00LogP6 q11EdgeS003G018082P00LogPositive
    q11EdgeS003G018082P00LogDown_exact q11EdgeS003G018082P00LogUp_exact q11EdgeS003G018082P00LogY_exact q11EdgeS003G018082P00LogH0_exact q11EdgeS003G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00LogDown = N3.frac (1251432644835) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P00LogUp = N3.frac (312858161209) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082P00LogY = N3.frac (151921017059) (2350944272611) := rfl
  have hBridge7 : q11EdgeS003G018082P00LogH0 = N3.frac (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924) (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495) := rfl
  have hBridge8 : q11EdgeS003G018082P00LogP6 = N3.frac (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881) (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1251432644835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251432644834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2350944272611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2350944272610 rfl
  have hInt15 : (0 : Int) * 2350944272611 ≤ (151921017059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151921017059 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151921017059 : Int) * (2556431537688920200359537603416463787685277310256291546934891686225376692564301039211795036562953604191514799023280083710723924 : Int) * (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) = (388375679247404047194111010181984571770390768374591703763973179025362727829762176632506541663692003229804653685466690135551837279243419516 : Int) * 2350944272611 * 2552869091021383391868348319522205557695489130235939810840413517651323899470652142159642916529970598561043369060880533728847495 := rfl
  have hBridge21 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0) = N3.frac (388375679247404047194111010181984571770390768374591703763973179025362727829762176632506541663692003229804653685466690135551837279243419516) (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (388375679247404047194111010181984571770390768374591703763973179025362727829762176632506541663692003229804653685466690135551837279243419516 : Int) * (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) = (776751358494808094388222020363969143540781536749183407527946358050725455659524353265013083327384006459609307370933380271103674558486839032 : Int) * 1 * 6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) = N3.frac (776751358494808094388222020363969143540781536749183407527946358050725455659524353265013083327384006459609307370933380271103674558486839032) (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (67011655943929464892971711235701675040240936602342536925109690343652412020822603619138173429621172829791447569557308968059085076621398934067364723498262384103731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151921017059 : Int) * (151152143490094544155691497215871985511761498127514906048548314336922153422096347613871552301528071209704179748518480332426881377152881 : Int) * (67011655943929464892971711235701675040240936602342536925109690343652412020822603619138173429621172829791447569557308968059085076621398934067364723498262384103731 : Int) = (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 2350944272611 * 28504144791788340793638784735424973768538685986243318228478630184242822825300147681629002559421728507048495214926421017154183668008355373263505239921 := rfl
  have hBridge31 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) = N3.frac (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979) (67011655943929464892971711235701675040240936602342536925109690343652412020822603619138173429621172829791447569557308968059085076621398934067364723498262384103731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2350944272611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (151921017059 : Int) * (151921017059 : Int) * (5526938972922463884757321 : Int) = (23079995424240969009481 : Int) * 2350944272611 * 2350944272611 := rfl
  have hBridge36 : (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) = N3.frac (23079995424240969009481) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082P00LogY ^ 2) = (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogY) := pow_two q11EdgeS003G018082P00LogY
  have hBridge38 : (q11EdgeS003G018082P00LogY ^ 2) = N3.frac (23079995424240969009481) (5526938972922463884757321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5526938972922463884757321 - (23079995424240969009481 : Int) * 1) * (5526938972922463884757321 : Int) = (5503858977498222915747840 : Int) * 1 * 5526938972922463884757321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2)) = N3.frac (5503858977498222915747840) (5526938972922463884757321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (67011655943929464892971711235701675040240936602342536925109690343652412020822603619138173429621172829791447569557308968059085076621398934067364723498262384103731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5526938972922463884757321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (66731821351918600750245797258672855188788505441918744264673603407945824299054132127497396050514507232623288574932133554851584684213498564408838207917571430154240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5503858977498222915747840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 5526938972922463884757321 * (66731821351918600750245797258672855188788505441918744264673603407945824299054132127497396050514507232623288574932133554851584684213498564408838207917571430154240 : Int) = (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 67011655943929464892971711235701675040240936602342536925109690343652412020822603619138173429621172829791447569557308968059085076621398934067364723498262384103731 * (5503858977498222915747840 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))) = N3.frac (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979) (66731821351918600750245797258672855188788505441918744264673603407945824299054132127497396050514507232623288574932133554851584684213498564408838207917571430154240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66731821351918600750245797258672855188788505441918744264673603407945824299054132127497396050514507232623288574932133554851584684213498564408838207917571430154240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * (33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 : Int) = (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 1 * 66731821351918600750245797258672855188788505441918744264673603407945824299054132127497396050514507232623288574932133554851584684213498564408838207917571430154240 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2)))) = N3.frac (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979) (33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G018082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G018082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G018082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((312858161209 : Int) * 1099511627776 - (1251432644835 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1251432644835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1251432644835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1251432644835 : Int) = (1 : Int) * 1099511627776 * (1251432644835 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) / q11EdgeS003G018082P00LogDown) = N3.frac (1) (1251432644835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((776751358494808094388222020363969143540781536749183407527946358050725455659524353265013083327384006459609307370933380271103674558486839032 : Int) * 33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 - (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445) * (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) = (142504331257852244375858738683313699411593752700175115009027487961664804364787233548783711895672197247495313488008345049239898441152304295462527008378427883489389 : Int) * 6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 * 33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) = N3.frac (142504331257852244375858738683313699411593752700175115009027487961664804364787233548783711895672197247495313488008345049239898441152304295462527008378427883489389) (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((142504331257852244375858738683313699411593752700175115009027487961664804364787233548783711895672197247495313488008345049239898441152304295462527008378427883489389 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) * (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Int) = (159160467857395108620866651893267165723805966712511196153851214812404724478081517014002555225207494413207180141368292319838875615502274025214286382940166011027455830207805536989 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogK : Rat) * L2.lo)) = N3.frac (159160467857395108620866651893267165723805966712511196153851214812404724478081517014002555225207494413207180141368292319838875615502274025214286382940166011027455830207805536989) (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((776751358494808094388222020363969143540781536749183407527946358050725455659524353265013083327384006459609307370933380271103674558486839032 : Int) * 33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 + (22963187369663069040199636700473738916492519402169588599078290744565244743593314453388574042235256818016835457918278380559380236568612247251996979 : Int) * 6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445) * (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) = (142504331257853759946225136445870352587615983966943603515308031154512343531976374854936789054426120893382101014958334160380121047525421214558140536786746515290003 : Int) * 6001652968262370929242890112313115755898843286718388565406192889857243473962192388291310683041050317015308386558056608542334825640124459445 * 33365910675959300375122898629336427594394252720959372132336801703972912149527066063748698025257253616311644287466066777425792342106749282204419103958785715077120 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) = N3.frac (142504331257853759946225136445870352587615983966943603515308031154512343531976374854936789054426120893382101014958334160380121047525421214558140536786746515290003) (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1251432644835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((142504331257853759946225136445870352587615983966943603515308031154512343531976374854936789054426120893382101014958334160380121047525421214558140536786746515290003 : Int) * 1251432644835 + (1 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) * (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) = (142504331258733611576155912649425146164504529215658623496131399860227200676904104888579525484443701700367034832543697167582130788803492759991098721531227054962579 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 * 1251432644835 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) / q11EdgeS003G018082P00LogDown)) = N3.frac (142504331258733611576155912649425146164504529215658623496131399860227200676904104888579525484443701700367034832543697167582130788803492759991098721531227054962579) (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((142504331258733611576155912649425146164504529215658623496131399860227200676904104888579525484443701700367034832543697167582130788803492759991098721531227054962579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960) * (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Int) = (159160467857479162347301295073229777930996374258079634942106327706286113607038416681004091193095400565272374787650710652608155178511912703940356215525676705922120753004176983331 : Int) * 1101075052306656912379055654768102110615010339791659280367114456231106100934393180103707034833489369338284261486380203655051147289522726312745830430639928597544960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) / q11EdgeS003G018082P00LogDown)) + ((q11EdgeS003G018082P00LogK : Rat) * L2.hi)) = N3.frac (159160467857479162347301295073229777930996374258079634942106327706286113607038416681004091193095400565272374787650710652608155178511912703940356215525676705922120753004176983331) (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1666548757885 : Int) * 105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 ≤ (159160467857395108620866651893267165723805966712511196153851214812404724478081517014002555225207494413207180141368292319838875615502274025214286382940166011027455830207805536989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91196658327025235832110752441637520144166621099932043547121204017384290902668450317830885438559068355358796080592686388230855922075002137329881607349757139725738315641167806464 rfl
  have hInt114 : (159160467857395108620866651893267165723805966712511196153851214812404724478081517014002555225207494413207180141368292319838875615502274025214286382940166011027455830207805536989 : Int) * 1099511627776 < ((1666548757885 : Int)+1) * 105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13810041455027463483823968052451807726680159657176576177830965041520938754923672723675599054075644754447671117433990138320500135046534719583287340884794156274261684358832193535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogK : Rat) * L2.lo))) = N3.frac (1666548757885) 1099511627776 := root129_rdn_cert (1666548757885 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1666548757887 : Int)-1) * 105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 < (159160467857479162347301295073229777930996374258079634942106327706286113607038416681004091193095400565272374787650710652608155178511912703940356215525676705922120753004176983331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78608008117765660194604686696521364274106867628219592528341146809950591056247492420967758907451104853814656955500624033217281088664408913559383515005127965653477069461028601855 rfl
  have hInt118 : (159160467857479162347301295073229777930996374258079634942106327706286113607038416681004091193095400565272374787650710652608155178511912703940356215525676705922120753004176983331 : Int) * 1099511627776 ≤ (1666548757887 : Int) * 105006699782052699315934720494089327870846780757108619724952169058905229657592123041506484492634713109806467198026676526551356057121536856913168948234551296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26398691664287039121330033797567963596739913128889027196611022248954638601344630620538725585183608255991810242526052493334074968457127943353785433229423330346522930538971398144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) / q11EdgeS003G018082P00LogDown)) + ((q11EdgeS003G018082P00LogK : Rat) * L2.hi))) = N3.frac (1666548757887) 1099511627776 := root129_rup_cert (1666548757887 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082P00LogPositive.lo = N3.frac (1666548757885) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G018082P00LogPositive.hi = N3.frac (1666548757887) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1666548757885 : Int) * 1099511627776 = (1666548757885 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogK : Rat) * L2.lo))) = q11EdgeS003G018082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1666548757887 : Int) * 1099511627776 = (1666548757887 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P00LogY * q11EdgeS003G018082P00LogP6) / ((1 : Rat) - (q11EdgeS003G018082P00LogY ^ 2))))) + ((q11EdgeS003G018082P00LogUp - q11EdgeS003G018082P00LogDown) / q11EdgeS003G018082P00LogDown)) + ((q11EdgeS003G018082P00LogK : Rat) * L2.hi))) = q11EdgeS003G018082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082P00LogValue : QI := ⟨((1666548757885 : Rat) / 1099511627776), ((1666548757887 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P00LogValue_exact : logI q11EdgeS003G018082P00LogArgument = q11EdgeS003G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P00LogArgument q11EdgeS003G018082P00LogK q11EdgeS003G018082P00LogPositive q11EdgeS003G018082P00LogValue q11EdgeS003G018082P00LogK_exact q11EdgeS003G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00LogArgument = N3.frac (117765119493750926260482435555352111606587201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (117765119493750926260482435555352111606587201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117765119493750926260482435555352111606587200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P00LogPositive.lo = N3.frac (1666548757885) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082P00LogPositive.hi = N3.frac (1666548757887) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P00LogValue.lo = N3.frac (1666548757885) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082P00LogValue.hi = N3.frac (1666548757887) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1666548757885 : Int) * 1099511627776 = (1666548757885 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082P00LogPositive.lo = q11EdgeS003G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1666548757887 : Int) * 1099511627776 = (1666548757887 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P00LogPositive.hi = q11EdgeS003G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P00AtanMagnitude : Rat := ((3582530473849093344117 : Rat) / 500488442450000000000)
def q11EdgeS003G018082P00AtanReduced : Rat := ((500488442450000000000 : Rat) / 3582530473849093344117)
def q11EdgeS003G018082P00AtanRatio : Rat := ((-1580576704049093344117 : Rat) / 14830610337846373376468)
def q11EdgeS003G018082P00AtanDown : Rat := ((-117180778479 : Rat) / 1099511627776)
def q11EdgeS003G018082P00AtanUp : Rat := ((-58590389239 : Rat) / 549755813888)
def q11EdgeS003G018082P00AtanIndex : Nat := 1
theorem q11EdgeS003G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P00AtanArgument = q11EdgeS003G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P00AtanArgument = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (0 : Int) * 500488442450000000000 ≤ (3582530473849093344117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3582530473849093344117 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P00AtanMagnitude = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3582530473849093344117 : Int) * 500488442450000000000 = (3582530473849093344117 : Int) * 500488442450000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P00AtanArgument = q11EdgeS003G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P00AtanMagnitude = q11EdgeS003G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P00AtanMagnitude = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt5 : (1 : Int) * 500488442450000000000 < (3582530473849093344117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082042031399093344116 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (500488442450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 500488442450000000000 * (3582530473849093344117 : Int) = (500488442450000000000 : Int) * 1 * (3582530473849093344117 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P00AtanMagnitude) = N3.frac (500488442450000000000) (3582530473849093344117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P00AtanReduced = N3.frac (500488442450000000000) (3582530473849093344117) := rfl
  have hInt14 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500488442450000000000 : Int) * 3582530473849093344117 = (500488442450000000000 : Int) * 3582530473849093344117 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P00AtanMagnitude) = q11EdgeS003G018082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P00AtanIndex_exact : atIdx q11EdgeS003G018082P00AtanReduced = q11EdgeS003G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P00AtanReduced = N3.frac (500488442450000000000) (3582530473849093344117) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3582530473849093344117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582530473849093344116 rfl
  have hInt12 : (1 : Int) * 3582530473849093344117 ≤ (500488442450000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 421377065750906655883 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3582530473849093344117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3582530473849093344116 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (500488442450000000000 : Int) * 8 < (3 : Int) * 3582530473849093344117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6743683881947280032350 rfl
  have hBridge25 : q11EdgeS003G018082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P00AtanIndex]
theorem q11EdgeS003G018082P00AtanRatio_exact : (q11EdgeS003G018082P00AtanReduced - (q11EdgeS003G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P00AtanReduced * ((q11EdgeS003G018082P00AtanIndex : Rat) / 4)) = q11EdgeS003G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P00AtanReduced = N3.frac (500488442450000000000) (3582530473849093344117) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14330121895396373376468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((500488442450000000000 : Int) * 4 - (1 : Int) * 3582530473849093344117) * (14330121895396373376468 : Int) = (-1580576704049093344117 : Int) * 3582530473849093344117 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P00AtanReduced - ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1580576704049093344117) (14330121895396373376468) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500488442450000000000 : Int) * (1 : Int) * (3582530473849093344117 : Int) = (125122110612500000000 : Int) * 3582530473849093344117 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P00AtanReduced * ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (125122110612500000000) (3582530473849093344117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3582530473849093344117 + (125122110612500000000 : Int) * 1) * (3582530473849093344117 : Int) = (3707652584461593344117 : Int) * 1 * 3582530473849093344117 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P00AtanReduced * ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3707652584461593344117) (3582530473849093344117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14330121895396373376468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3582530473849093344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14830610337846373376468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3707652584461593344117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1580576704049093344117 : Int) * 3582530473849093344117 * (14830610337846373376468 : Int) = (-1580576704049093344117 : Int) * 14330121895396373376468 * (3707652584461593344117 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P00AtanReduced - ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P00AtanReduced * ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1580576704049093344117) (14830610337846373376468) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P00AtanRatio = N3.frac (-1580576704049093344117) (14830610337846373376468) := rfl
  have hInt35 : (14830610337846373376468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14830610337846373376468 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1580576704049093344117 : Int) * 14830610337846373376468 = (-1580576704049093344117 : Int) * 14830610337846373376468 := rfl
  have hBridge38 : ((q11EdgeS003G018082P00AtanReduced - ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P00AtanReduced * ((q11EdgeS003G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P00AtanDown_exact : rdn q11EdgeS003G018082P00AtanRatio = q11EdgeS003G018082P00AtanDown := by
  have hBridge1 : q11EdgeS003G018082P00AtanRatio = N3.frac (-1580576704049093344117) (14830610337846373376468) := rfl
  have hInt2 : 0 < (14830610337846373376468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117180778479 : Int) * 14830610337846373376468 ≤ (-1580576704049093344117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13699595554369996038380 rfl
  have hInt4 : (-1580576704049093344117 : Int) * 1099511627776 < ((-117180778479 : Int)+1) * 14830610337846373376468 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131014783476377338087 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P00AtanRatio) = N3.frac (-117180778479) 1099511627776 := root129_rdn_cert (-117180778479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117180778479 : Int) * 1099511627776 = (-117180778479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P00AtanRatio) = q11EdgeS003G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P00AtanUp_exact : rup q11EdgeS003G018082P00AtanRatio = q11EdgeS003G018082P00AtanUp := by
  have hBridge1 : q11EdgeS003G018082P00AtanRatio = N3.frac (-1580576704049093344117) (14830610337846373376468) := rfl
  have hInt2 : 0 < (14830610337846373376468 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117180778478 : Int)-1) * 14830610337846373376468 < (-1580576704049093344117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13699595554369996038379 rfl
  have hInt4 : (-1580576704049093344117 : Int) * 1099511627776 ≤ (-117180778478 : Int) * 14830610337846373376468 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1131014783476377338088 rfl
  have hBridge5 : (rup q11EdgeS003G018082P00AtanRatio) = N3.frac (-117180778478) 1099511627776 := root129_rup_cert (-117180778478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P00AtanUp = N3.frac (-58590389239) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117180778478 : Int) * 549755813888 = (-58590389239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P00AtanRatio) = q11EdgeS003G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P00AtanH0 : Rat := ((990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G018082P00AtanH1 : Rat := ((816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G018082P00AtanH2 : Rat := ((134953123982413110887228755706500603829291355686521122069113352717157676477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G018082P00AtanH3 : Rat := ((15935814221663998830045327250768856219923268570055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G018082P00AtanH4 : Rat := ((13174602002156420695786967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P00AtanP1 : Rat := ((13731334844944469553441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082P00AtanP2 : Rat := ((188549556623986159713415069533785041954940481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082P00AtanP3 : Rat := ((2589037096869771476592720150337839017061530027339088049733803745121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082P00AtanP4 : Rat := ((35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082P00AtanP5 : Rat := ((488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082P00AtanP6 : Rat := ((6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082P00AtanH6_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 6 0 = q11EdgeS003G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P00AtanH5_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 5 1 = q11EdgeS003G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13731334844944469553441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH6)) = q11EdgeS003G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 5 0 q11EdgeS003G018082P00AtanH6 q11EdgeS003G018082P00AtanH5 q11EdgeS003G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d24c7b2498744b04 : q11EdgeS003G018082P00AtanH4 = N3.frac (13174602002156420695786967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanH4_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 4 2 = q11EdgeS003G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH4 = N3.frac (13174602002156420695786967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d24c7b2498744b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13731334844944469553441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13731334844944469553441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH5) = N3.frac (-13731334844944469553441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13731334844944469553441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13174602002156420695786967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH5)) = N3.frac (13174602002156420695786967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13174602002156420695786967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13174602002156420695786967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH5)) = q11EdgeS003G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 4 1 q11EdgeS003G018082P00AtanH5 q11EdgeS003G018082P00AtanH4 q11EdgeS003G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3bcd3dd9cb94da5 : q11EdgeS003G018082P00AtanH3 = N3.frac (15935814221663998830045327250768856219923268570055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanH3_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 3 3 = q11EdgeS003G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH3 = N3.frac (15935814221663998830045327250768856219923268570055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3bcd3dd9cb94da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH4 = N3.frac (13174602002156420695786967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d24c7b2498744b04
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13731334844944469553441 : Int) * (13174602002156420695786967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20100541282276181456457987015750999470284200383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH4) = N3.frac (-20100541282276181456457987015750999470284200383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20100541282276181456457987015750999470284200383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15935814221663998830045327250768856219923268570055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH4)) = N3.frac (15935814221663998830045327250768856219923268570055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15935814221663998830045327250768856219923268570055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15935814221663998830045327250768856219923268570055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH4)) = q11EdgeS003G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 3 2 q11EdgeS003G018082P00AtanH4 q11EdgeS003G018082P00AtanH3 q11EdgeS003G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6ba56aa2d7fc669f : q11EdgeS003G018082P00AtanH2 = N3.frac (134953123982413110887228755706500603829291355686521122069113352717157676477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanH2_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 2 4 = q11EdgeS003G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH2 = N3.frac (134953123982413110887228755706500603829291355686521122069113352717157676477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ba56aa2d7fc669f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH3 = N3.frac (15935814221663998830045327250768856219923268570055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3bcd3dd9cb94da5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13731334844944469553441 : Int) * (15935814221663998830045327250768856219923268570055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-218820001104496498137030370140824377884980874580307541250064956474809255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH3) = N3.frac (-218820001104496498137030370140824377884980874580307541250064956474809255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-218820001104496498137030370140824377884980874580307541250064956474809255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134953123982413110887228755706500603829291355686521122069113352717157676477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH3)) = N3.frac (134953123982413110887228755706500603829291355686521122069113352717157676477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134953123982413110887228755706500603829291355686521122069113352717157676477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134953123982413110887228755706500603829291355686521122069113352717157676477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH3)) = q11EdgeS003G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 2 3 q11EdgeS003G018082P00AtanH3 q11EdgeS003G018082P00AtanH2 q11EdgeS003G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6c893a4c700998b8 : q11EdgeS003G018082P00AtanH1 = N3.frac (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanH1_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 1 5 = q11EdgeS003G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH1 = N3.frac (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c893a4c700998b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH2 = N3.frac (134953123982413110887228755706500603829291355686521122069113352717157676477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ba56aa2d7fc669f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13731334844944469553441 : Int) * (134953123982413110887228755706500603829291355686521122069113352717157676477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1853086533773820309471377586208680136880320925925772685910323656494199017830293499269017340107357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH2) = N3.frac (-1853086533773820309471377586208680136880320925925772685910323656494199017830293499269017340107357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1853086533773820309471377586208680136880320925925772685910323656494199017830293499269017340107357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH2)) = N3.frac (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH2)) = q11EdgeS003G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 1 4 q11EdgeS003G018082P00AtanH2 q11EdgeS003G018082P00AtanH1 q11EdgeS003G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ab0236336dd8da7 : q11EdgeS003G018082P00AtanH0 = N3.frac (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanH0_exact : hsum (-q11EdgeS003G018082P00AtanDown ^ 2) 0 6 = q11EdgeS003G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge8 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (-13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P00AtanH0 = N3.frac (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ab0236336dd8da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P00AtanH1 = N3.frac (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6c893a4c700998b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13731334844944469553441 : Int) * (816795749228228920793669224116651523711400278329533998371880048042071997372055731261033351450259689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3738565310860034868342906246978913439848453884716515583320377952784137988499166220104294573417107224554245964731104513283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH1) = N3.frac (-3738565310860034868342906246978913439848453884716515583320377952784137988499166220104294573417107224554245964731104513283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3738565310860034868342906246978913439848453884716515583320377952784137988499166220104294573417107224554245964731104513283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH1)) = N3.frac (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P00AtanDown ^ 2)) * q11EdgeS003G018082P00AtanH1)) = q11EdgeS003G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P00AtanDown ^ 2) 0 5 q11EdgeS003G018082P00AtanH1 q11EdgeS003G018082P00AtanH0 q11EdgeS003G018082P00AtanH1_exact hBridge33
theorem q11EdgeS003G018082P00AtanP0_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e7d93a5366d21ce3 : q11EdgeS003G018082P00AtanP1 = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP1_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP1 = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7d93a5366d21ce3
  have hBridge2 : q11EdgeS003G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP0 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13731334844944469553441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13731334844944469553441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP0 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 0 q11EdgeS003G018082P00AtanP0 q11EdgeS003G018082P00AtanP1 q11EdgeS003G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9cf42ce24eba8037 : q11EdgeS003G018082P00AtanP2 = N3.frac (188549556623986159713415069533785041954940481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP2_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP2 = N3.frac (188549556623986159713415069533785041954940481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cf42ce24eba8037
  have hBridge2 : q11EdgeS003G018082P00AtanP1 = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e7d93a5366d21ce3
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13731334844944469553441 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (188549556623986159713415069533785041954940481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP1 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (188549556623986159713415069533785041954940481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188549556623986159713415069533785041954940481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (188549556623986159713415069533785041954940481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP1 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 1 q11EdgeS003G018082P00AtanP1 q11EdgeS003G018082P00AtanP2 q11EdgeS003G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_42d77a0d69f1cb3c : q11EdgeS003G018082P00AtanP3 = N3.frac (2589037096869771476592720150337839017061530027339088049733803745121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP3_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP3 = N3.frac (2589037096869771476592720150337839017061530027339088049733803745121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42d77a0d69f1cb3c
  have hBridge2 : q11EdgeS003G018082P00AtanP2 = N3.frac (188549556623986159713415069533785041954940481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9cf42ce24eba8037
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188549556623986159713415069533785041954940481 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2589037096869771476592720150337839017061530027339088049733803745121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP2 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (2589037096869771476592720150337839017061530027339088049733803745121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2589037096869771476592720150337839017061530027339088049733803745121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2589037096869771476592720150337839017061530027339088049733803745121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP2 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 2 q11EdgeS003G018082P00AtanP2 q11EdgeS003G018082P00AtanP3 q11EdgeS003G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9cf84fe311084aed : q11EdgeS003G018082P00AtanP4 = N3.frac (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP4_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP4 = N3.frac (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9cf84fe311084aed
  have hBridge2 : q11EdgeS003G018082P00AtanP3 = N3.frac (2589037096869771476592720150337839017061530027339088049733803745121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_42d77a0d69f1cb3c
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2589037096869771476592720150337839017061530027339088049733803745121 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP3 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP3 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 3 q11EdgeS003G018082P00AtanP3 q11EdgeS003G018082P00AtanP4 q11EdgeS003G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce7b8e39b9703636 : q11EdgeS003G018082P00AtanP5 = N3.frac (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP5_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP5 = N3.frac (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce7b8e39b9703636
  have hBridge2 : q11EdgeS003G018082P00AtanP4 = N3.frac (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9cf84fe311084aed
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35550935303101763117577724722504132851260758958082541985434945301853947518200764252511361 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP4 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP4 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 4 q11EdgeS003G018082P00AtanP4 q11EdgeS003G018082P00AtanP5 q11EdgeS003G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0cd3f12b82bcb89a : q11EdgeS003G018082P00AtanP6 = N3.frac (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanP6_exact : (q11EdgeS003G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P00AtanP6 = N3.frac (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cd3f12b82bcb89a
  have hBridge2 : q11EdgeS003G018082P00AtanP5 = N3.frac (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ce7b8e39b9703636
  have hBridge3 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-117180778479 : Int) * (-117180778479 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13731334844944469553441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P00AtanDown ^ 2) = (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanDown) := pow_two q11EdgeS003G018082P00AtanDown
  have hBridge10 : (q11EdgeS003G018082P00AtanDown ^ 2) = N3.frac (13731334844944469553441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488161796697847717164359484554199628000794232808311131279682763785183083671015737129856991838517005286449143201 : Int) * (13731334844944469553441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P00AtanP5 * (q11EdgeS003G018082P00AtanDown ^ 2)) = N3.frac (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P00AtanP5 * (q11EdgeS003G018082P00AtanDown ^ 2)) = q11EdgeS003G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P00AtanDown ^ 2) 5 q11EdgeS003G018082P00AtanP5 q11EdgeS003G018082P00AtanP6 q11EdgeS003G018082P00AtanP5_exact hBridge19
def q11EdgeS003G018082P00AtanSeries : QI := ⟨((-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119 : Rat) / (5005 * 2 ^ 520)), ((-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G018082P00AtanShifted : QI := ⟨((227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961 : Rat) / (477313995361328125 * 2 ^ 520)), ((227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G018082P00AtanPositive : QI := ⟨((2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G018082P00AtanValue : QI := ⟨((393623014321 : Rat) / 274877906944), ((787246028643 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_85542cd682e2b292 : q11EdgeS003G018082P00AtanSeries.lo = N3.frac (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_418f6c0cdd6a00dc : q11EdgeS003G018082P00AtanSeries.hi = N3.frac (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanSeries_exact : atser q11EdgeS003G018082P00AtanRatio = q11EdgeS003G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P00AtanRatio q11EdgeS003G018082P00AtanDown q11EdgeS003G018082P00AtanUp q11EdgeS003G018082P00AtanH0 q11EdgeS003G018082P00AtanP6 q11EdgeS003G018082P00AtanSeries
    q11EdgeS003G018082P00AtanDown_exact q11EdgeS003G018082P00AtanUp_exact q11EdgeS003G018082P00AtanH0_exact q11EdgeS003G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00AtanDown = N3.frac (-117180778479) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P00AtanUp = N3.frac (-58590389239) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082P00AtanH0 = N3.frac (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8ab0236336dd8da7
  have hBridge7 : q11EdgeS003G018082P00AtanP6 = N3.frac (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0cd3f12b82bcb89a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-117180778479 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117180778478 rfl
  have hBridge11 : q11EdgeS003G018082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-117180778479 : Int) * (990427637752599772149185974974180658177088276354534536856483474315365196487984693712309166439435957878268475244776680436477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-116059081618966651306559635473623101450375801264728645230534451018673095275644843179044764588100686149840553045747271492051784368178483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) = N3.frac (-116059081618966651306559635473623101450375801264728645230534451018673095275644843179044764588100686149840553045747271492051784368178483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P00AtanDown) = N3.frac (117180778479) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-117180778479) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (117180778479 : Int) * (6703113088967854452638998727037005031676841768254089058387560049142817314519522378010741436971171652086267058636414254211605531304641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) = N3.frac (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat)) = N3.frac (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-116059081618966651306559635473623101450375801264728645230534451018673095275644843179044764588100686149840553045747271492051784368178483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) - (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat))) = N3.frac (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-116059081618966651306559635473623101450375801264728645230534451018673095275644843179044764588100686149840553045747271492051784368178483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (785476009998027571366604306789286274652532373160117064536850371047914829566677822098559993008265006072205318396108562525648140554740236885621039 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1823988664808792823158349632836688373296106215042713171401165077020539925371097394006329144842110387038725711259213024880378435511791129552210505003795091243089 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) + (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat))) = N3.frac (-1823988664808792823158349632836688373296106215042713171401165077020539925371097394006329144842110387038725711259213024880378435511791129552210505003795091243089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58590389239 : Int) * 1099511627776 - (-117180778479 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G018082P00AtanUp - q11EdgeS003G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1823988664808792823158349632836688373296106215042713171401165077020539925371097394006329144842110387038725711259213024880378435511791129552210505003795091243089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) + (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P00AtanUp - q11EdgeS003G018082P00AtanDown)) = N3.frac (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P00AtanSeries.lo = N3.frac (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85542cd682e2b292
  have hBridge53 : q11EdgeS003G018082P00AtanSeries.hi = N3.frac (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418f6c0cdd6a00dc
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) - (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat))) = q11EdgeS003G018082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P00AtanDown * q11EdgeS003G018082P00AtanH0) + (((-q11EdgeS003G018082P00AtanDown) * q11EdgeS003G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P00AtanUp - q11EdgeS003G018082P00AtanDown)) = q11EdgeS003G018082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_463922c3ddf0cac6 : q11EdgeS003G018082P00AtanShifted.lo = N3.frac (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa47cfea7450a4e2 : q11EdgeS003G018082P00AtanShifted.hi = N3.frac (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanShifted_exact : atanS q11EdgeS003G018082P00AtanReduced = q11EdgeS003G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P00AtanReduced q11EdgeS003G018082P00AtanRatio q11EdgeS003G018082P00AtanIndex q11EdgeS003G018082P00AtanSeries q11EdgeS003G018082P00AtanShifted
    q11EdgeS003G018082P00AtanIndex_exact q11EdgeS003G018082P00AtanRatio_exact q11EdgeS003G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P00AtanSeries.lo = N3.frac (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85542cd682e2b292
  have hBridge9 : q11EdgeS003G018082P00AtanSeries.hi = N3.frac (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418f6c0cdd6a00dc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1823988664809397639686048114066640658612333965474195621328498367160233300156804288425095486765126278233342075313888622975543439104935878620437654986197019443119 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P00AtanSeries.lo) = N3.frac (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1823988664793168471664018091718623479160991417682441437697126896410489844788172408453536217913408254992892933943558091090115795364199412433935667135837108912209 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P00AtanSeries.hi) = N3.frac (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P00AtanShifted.lo = N3.frac (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463922c3ddf0cac6
  have hBridge21 : q11EdgeS003G018082P00AtanShifted.hi = N3.frac (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa47cfea7450a4e2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P00AtanSeries.lo) = q11EdgeS003G018082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P00AtanSeries.hi) = q11EdgeS003G018082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f23eef2ce839bf70 : q11EdgeS003G018082P00AtanPositive.lo = N3.frac (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fb3d56d04c4737f : q11EdgeS003G018082P00AtanPositive.hi = N3.frac (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P00AtanPositive_exact : atanP q11EdgeS003G018082P00AtanMagnitude = q11EdgeS003G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P00AtanMagnitude q11EdgeS003G018082P00AtanReduced q11EdgeS003G018082P00AtanShifted q11EdgeS003G018082P00AtanPositive
    q11EdgeS003G018082P00AtanReduced_exact q11EdgeS003G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00AtanMagnitude = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (1 : Int) * 500488442450000000000 < (3582530473849093344117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3082042031399093344116 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P00AtanShifted.lo = N3.frac (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_463922c3ddf0cac6
  have hBridge24 : q11EdgeS003G018082P00AtanShifted.hi = N3.frac (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa47cfea7450a4e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (227407268631784857591551116795311852663257608568383719901413970608808020875130263847302631915997162073024669885527835608134519618896574398517528627421180338015409456979049087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P00AtanShifted.hi) = N3.frac (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (227407268630237123516349287396491845236535371811948653994526439859776887324233507714720643344389258422614727986052631909681664339045535667802942045208876000209477124787864961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P00AtanShifted.lo) = N3.frac (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P00AtanPositive.lo = N3.frac (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f23eef2ce839bf70
  have hBridge46 : q11EdgeS003G018082P00AtanPositive.hi = N3.frac (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb3d56d04c4737f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P00AtanShifted.hi) = q11EdgeS003G018082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P00AtanShifted.lo) = q11EdgeS003G018082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P00AtanValue_exact : atanI q11EdgeS003G018082P00AtanArgument = q11EdgeS003G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P00AtanArgument q11EdgeS003G018082P00AtanMagnitude q11EdgeS003G018082P00AtanPositive q11EdgeS003G018082P00AtanValue
    q11EdgeS003G018082P00AtanMagnitude_exact q11EdgeS003G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00AtanArgument = N3.frac (3582530473849093344117) (500488442450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (500488442450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500488442449999999999 rfl
  have hInt7 : (0 : Int) * 500488442450000000000 ≤ (3582530473849093344117 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3582530473849093344117 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P00AtanPositive.lo = N3.frac (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f23eef2ce839bf70
  have hBridge10 : q11EdgeS003G018082P00AtanPositive.hi = N3.frac (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1fb3d56d04c4737f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1574492057284 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1403347000338984631199528532506839880435547308641939324556882466023842818810547599668915292433781014967916914946305182735905699940473984776084291582512107030328577462766665728 rfl
  have hInt13 : (2346078617863825912405445397411954642551123815201830342086117399021482774034281030886986917828434765869939421892011397104113170987740325091160668259091591233482914957703841153 : Int) * 1099511627776 < ((1574492057284 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234984998913034374742072910755373495248882035402614602579504863708272146289992015050161388775334015686101870459538632804207536960741654447106636475970580969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P00AtanPositive.lo) = N3.frac (1574492057284) 1099511627776 := root129_rdn_cert (1574492057284 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1574492057286 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1466766622483336479963044107023100173422031404182269611885406421208379789932239545601792607892593105479454204189677391828072904688337314871132141178330901379257458715938258943 rfl
  have hInt17 : (2346078617865373646488838886807034745007554059174576474871427076490736677220859723668229481225545367593944747197532175955836120194620582899575821025809973767404801930187438719 : Int) * 1099511627776 ≤ (1574492057286 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171565376768682525978557336239113202262397939862284315250980908523735175168300069117284073316521925174564581216166423712040332212878324352058786880151786620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G018082P00AtanPositive.hi) = N3.frac (1574492057286) 1099511627776 := root129_rup_cert (1574492057286 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P00AtanValue.lo = N3.frac (393623014321) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G018082P00AtanValue.hi = N3.frac (787246028643) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574492057284 : Int) * 274877906944 = (393623014321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P00AtanPositive.lo) = q11EdgeS003G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574492057286 : Int) * 549755813888 = (787246028643 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P00AtanPositive.hi) = q11EdgeS003G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P00 : EV := ⟨⟨((-97791200587 : Rat) / 1099511627776), ((-12223900073 : Rat) / 137438953472)⟩, ⟨((1666548757885 : Rat) / 2199023255552), ((1666548757887 : Rat) / 2199023255552)⟩, ⟨((393623014321 : Rat) / 274877906944), ((787246028643 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G018082P00AtU_exact : edge q11EdgeS003G018082P00U q11EdgeS003G018082Y = q11EdgeS003G018082P00 := by
  refine q11Edge082_exact q11EdgeS003G018082P00U q11EdgeS003G018082Y q11EdgeS003G018082P00LogArgument q11EdgeS003G018082P00AtanArgument q11EdgeS003G018082P00LogValue q11EdgeS003G018082P00AtanValue q11EdgeS003G018082P00
    q11EdgeS003G018082P00LogArgument_exact q11EdgeS003G018082P00AtanArgument_exact q11EdgeS003G018082P00LogValue_exact q11EdgeS003G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P00U = N3.frac (10747591421547280032351) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (10747591421547280032351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10747591421547280032351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P00LogValue.lo = N3.frac (1666548757885) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082P00LogValue.hi = N3.frac (1666548757887) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1666548757885 : Int) * (2199023255552 : Int) = (1666548757885 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) = N3.frac (1666548757885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1666548757887 : Int) * (2199023255552 : Int) = (1666548757887 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) = N3.frac (1666548757887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P00AtanValue.lo = N3.frac (393623014321) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G018082P00AtanValue.hi = N3.frac (787246028643) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1666548757885 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-532474497667 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-532474497667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10747591421547280032351 : Int) * (-532474497667 : Int) * (11184184903966938186329085706240000 : Int) = (-5722818343318546375116278234025117 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5722818343318546375116278234025117) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (393623014321 : Int) * (2184411114056042614517399552 : Int) = (923455168828084379655234375 : Int) * 1017195691380669649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.lo) = N3.frac (923455168828084379655234375) (2184411114056042614517399552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2184411114056042614517399552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11184184903966938186329085706240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5722818343318546375116278234025117 : Int) * 2184411114056042614517399552 + (923455168828084379655234375 : Int) * 11184184903966938186329085706240000) * (11184184903966938186329085706240000 : Int) = (-994727878918754351281478234025117 : Int) * 11184184903966938186329085706240000 * 2184411114056042614517399552 := rfl
  have hBridge57 : ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.lo)) = N3.frac (-994727878918754351281478234025117) (11184184903966938186329085706240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1666548757887 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-532474497665 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-532474497665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2236836980793387637265817141248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10747591421547280032351 : Int) * (-532474497665 : Int) * (2236836980793387637265817141248000 : Int) = (-1144563668659410238454636734792083 : Int) * 5085978456903348245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-1144563668659410238454636734792083) (2236836980793387637265817141248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (787246028643 : Int) * (4368822228112085229034799104 : Int) = (1846910337658514798884453125 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.hi) = N3.frac (1846910337658514798884453125) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2236836980793387637265817141248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2236836980793387637265817141248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1144563668659410238454636734792083 : Int) * 4368822228112085229034799104 + (1846910337658514798884453125 : Int) * 2236836980793387637265817141248000) * (2236836980793387637265817141248000 : Int) = (-198945575778250661425796734792083 : Int) * 2236836980793387637265817141248000 * 4368822228112085229034799104 := rfl
  have hBridge77 : ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.hi)) = N3.frac (-198945575778250661425796734792083) (2236836980793387637265817141248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11184184903966938186329085706240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-97791200587 : Int) * 11184184903966938186329085706240000 ≤ (-994727878918754351281478234025117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1800752563756556838760136424030208 rfl
  have hInt80 : (-994727878918754351281478234025117 : Int) * 1099511627776 < ((-97791200587 : Int)+1) * 11184184903966938186329085706240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9383432340210381347568949282209791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.lo))) = N3.frac (-97791200587) 1099511627776 := root129_rdn_cert (-97791200587 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2236836980793387637265817141248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-97791200584 : Int)-1) * 2236836980793387637265817141248000 < (-198945575778250661425796734792083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1934020115494324114765492982382591 rfl
  have hInt84 : (-198945575778250661425796734792083 : Int) * 1099511627776 ≤ (-97791200584 : Int) * 2236836980793387637265817141248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302816865299063522500324158865408 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.hi))) = N3.frac (-97791200584) 1099511627776 := root129_rup_cert (-97791200584 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P00.g.lo = N3.frac (-97791200587) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-97791200587 : Int) * 1099511627776 = (-97791200587 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.lo))) = q11EdgeS003G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P00.g.hi = N3.frac (-12223900073) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-97791200584 : Int) * 137438953472 = (-12223900073 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P00AtanValue.hi))) = q11EdgeS003G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P00.l.lo = N3.frac (1666548757885) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1666548757885 : Int) * 2199023255552 = (1666548757885 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.lo) = q11EdgeS003G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P00.l.hi = N3.frac (1666548757887) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1666548757887 : Int) * 2199023255552 = (1666548757887 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P00LogValue.hi) = q11EdgeS003G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P00.a.lo = N3.frac (393623014321) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (393623014321 : Int) * 274877906944 = (393623014321 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G018082P00AtanValue.lo = q11EdgeS003G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P00.a.hi = N3.frac (787246028643) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (787246028643 : Int) * 549755813888 = (787246028643 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G018082P00AtanValue.hi = q11EdgeS003G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P00_exact : edge (q11EdgeS003G018082X - pinnedEdge 0) q11EdgeS003G018082Y = q11EdgeS003G018082P00 := by
  rw [q11EdgeS003G018082P00U_exact]
  exact q11EdgeS003G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
