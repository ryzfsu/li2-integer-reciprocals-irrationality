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
def q11EdgeS003G018082P02U : Rat := ((9476096807321442971101 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082P02LogArgument : Rat := ((92050808830961887331291384332684238321152201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082P02AtanArgument : Rat := ((9476096807321442971101 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082P02U_exact : q11EdgeS003G018082X - pinnedEdge 2 = q11EdgeS003G018082P02U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (16 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (9476096807321442971101 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 2) = N3.frac (9476096807321442971101) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P02U = N3.frac (9476096807321442971101) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9476096807321442971101 : Int) * 5085978456903348245000 = (9476096807321442971101 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 2) = q11EdgeS003G018082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P02LogArgument_exact : q11EdgeS003G018082P02U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P02LogArgument := by
  have hBridge1 : q11EdgeS003G018082P02U = N3.frac (9476096807321442971101) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9476096807321442971101 : Int) * (9476096807321442971101 : Int) * (25867176864084963361486857491744580025000000 : Int) = (89796410701727644673268884332684238321152201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082P02U * q11EdgeS003G018082P02U) = N3.frac (89796410701727644673268884332684238321152201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02U ^ 2) = (q11EdgeS003G018082P02U * q11EdgeS003G018082P02U) := pow_two q11EdgeS003G018082P02U
  have hBridge8 : (q11EdgeS003G018082P02U ^ 2) = N3.frac (89796410701727644673268884332684238321152201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((89796410701727644673268884332684238321152201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P02U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P02LogArgument = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 = (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P02U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P02AtanArgument_exact : q11EdgeS003G018082P02U / q11EdgeS003G018082Y = q11EdgeS003G018082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P02U = N3.frac (9476096807321442971101) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9476096807321442971101 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (9476096807321442971101 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P02U / q11EdgeS003G018082Y) = N3.frac (9476096807321442971101) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P02AtanArgument = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9476096807321442971101 : Int) * 1501465327350000000000 = (9476096807321442971101 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P02U / q11EdgeS003G018082Y) = q11EdgeS003G018082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P02LogK : Int := 2
def q11EdgeS003G018082P02LogDown : Rat := ((978179172659 : Rat) / 1099511627776)
def q11EdgeS003G018082P02LogUp : Rat := ((244544793165 : Rat) / 274877906944)
def q11EdgeS003G018082P02LogY : Rat := ((-121332455117 : Rat) / 2077690800435)
theorem q11EdgeS003G018082P02LogK_exact : logRed q11EdgeS003G018082P02LogArgument = q11EdgeS003G018082P02LogK := by
  have hBridge1 : q11EdgeS003G018082P02LogArgument = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5267412212453471193074797083065115770687801 : Int) * 92050808830961887331291384332684238321152201 + (-18744587287205702696272555644071575556171863 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P02LogArgument.num = (92050808830961887331291384332684238321152201 : Int) ∧ q11EdgeS003G018082P02LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (5267412212453471193074797083065115770687801) (-18744587287205702696272555644071575556171863) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92050808830961887331291384332684238321152201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92050808830961887331291384332684238321152201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92050808830961887331291384332684238321152201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (92050808830961887331291384332684238321152201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P02LogArgument / pow2z (2 : Int)) = N3.frac (92050808830961887331291384332684238321152201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (92050808830961887331291384332684238321152201 : Int) * 3 ≤ (4 : Int) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137722403332473751789915566869860565436543397 rfl
  have hBridge42 : (q11EdgeS003G018082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (103468707456339853445947429966978320100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103468707456339853445947429966978320099999999 rfl
  have hInt45 : (2 : Int) * 103468707456339853445947429966978320100000000 ≤ (92050808830961887331291384332684238321152201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69215011580205955101979293064096074763456603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92050808830961887331291384332684238321152201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G018082P02LogDown_exact : rdn (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK) = q11EdgeS003G018082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogArgument = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92050808830961887331291384332684238321152201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK) = N3.frac (92050808830961887331291384332684238321152201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (978179172659 : Int) * 103468707456339853445947429966978320100000000 ≤ (92050808830961887331291384332684238321152201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89678159359135346287873550301103827455134976 rfl
  have hInt18 : (92050808830961887331291384332684238321152201 : Int) * 1099511627776 < ((978179172659 : Int)+1) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13790548097204507158073879665874492644865023 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK)) = N3.frac (978179172659) 1099511627776 := root129_rdn_cert (978179172659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P02LogDown = N3.frac (978179172659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978179172659 : Int) * 1099511627776 = (978179172659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK)) = q11EdgeS003G018082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P02LogUp_exact : rup (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK) = q11EdgeS003G018082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogArgument = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := rfl
  have hInt10 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103468707456339853445947429966978320100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92050808830961887331291384332684238321152201 : Int) * 1 * (103468707456339853445947429966978320100000000 : Int) = (92050808830961887331291384332684238321152201 : Int) * 25867176864084963361486857491744580025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK) = N3.frac (92050808830961887331291384332684238321152201) (103468707456339853445947429966978320100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103468707456339853445947429966978320100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((978179172660 : Int)-1) * 103468707456339853445947429966978320100000000 < (92050808830961887331291384332684238321152201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89678159359135346287873550301103827455134975 rfl
  have hInt18 : (92050808830961887331291384332684238321152201 : Int) * 1099511627776 ≤ (978179172660 : Int) * 103468707456339853445947429966978320100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13790548097204507158073879665874492644865024 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK)) = N3.frac (978179172660) 1099511627776 := root129_rup_cert (978179172660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P02LogUp = N3.frac (244544793165) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (978179172660 : Int) * 274877906944 = (244544793165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P02LogArgument / pow2z q11EdgeS003G018082P02LogK)) = q11EdgeS003G018082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P02LogY_exact : logCoordinate q11EdgeS003G018082P02LogDown = q11EdgeS003G018082P02LogY := by
  have hBridge1 : q11EdgeS003G018082P02LogDown = N3.frac (978179172659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((978179172659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-121332455117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P02LogDown - (1 : Rat)) = N3.frac (-121332455117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((978179172659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2077690800435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P02LogDown + (1 : Rat)) = N3.frac (2077690800435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-121332455117 : Int) * 1099511627776 * (2077690800435 : Int) = (-121332455117 : Int) * 1099511627776 * (2077690800435 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P02LogDown - (1 : Rat)) / (q11EdgeS003G018082P02LogDown + (1 : Rat))) = N3.frac (-121332455117) (2077690800435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P02LogDown = ((q11EdgeS003G018082P02LogDown - (1 : Rat)) / (q11EdgeS003G018082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P02LogDown = N3.frac (-121332455117) (2077690800435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt23 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-121332455117 : Int) * 2077690800435 = (-121332455117 : Int) * 2077690800435 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P02LogDown = q11EdgeS003G018082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P02LogH0 : Rat := ((12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452 : Rat) / 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125)
def q11EdgeS003G018082P02LogH1 : Rat := ((992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343 : Rat) / 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125)
def q11EdgeS003G018082P02LogH2 : Rat := ((137982224500896045084852405037290511436389660376863741521360246378128153312 : Rat) / 688230185474344917482611133183703392952935140535862161446378380018954328125)
def q11EdgeS003G018082P02LogH3 : Rat := ((22836390946456691499183313136068342938265221073583 : Rat) / 159430674338973618560457992229590839378704941083125)
def q11EdgeS003G018082P02LogH4 : Rat := ((587867700818728522634996 : Rat) / 5276087742703837884231275)
def q11EdgeS003G018082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P02LogP1 : Rat := ((14721564664718819483689 : Rat) / 4316799062212230996189225)
def q11EdgeS003G018082P02LogP2 : Rat := ((216724466177497727918258114981122920537048721 : Rat) / 18634754143516396974598986104757370836472006100625)
def q11EdgeS003G018082P02LogP3 : Rat := ((3190523243258699472142198006149521113025661527641879880225057811769 : Rat) / 80442489211287068277188314268225071903589821621074798091135135326890765625)
def q11EdgeS003G018082P02LogP4 : Rat := ((46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841 : Rat) / 347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625)
def q11EdgeS003G018082P02LogP5 : Rat := ((691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449 : Rat) / 1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625)
def q11EdgeS003G018082P02LogP6 : Rat := ((10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361 : Rat) / 6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625)
theorem q11EdgeS003G018082P02LogH6_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 6 0 = q11EdgeS003G018082P02LogH6 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P02LogH5_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 5 1 = q11EdgeS003G018082P02LogH5 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4316799062212230996189225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH6)) = q11EdgeS003G018082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 5 0 q11EdgeS003G018082P02LogH6 q11EdgeS003G018082P02LogH5 q11EdgeS003G018082P02LogH6_exact hBridge32
theorem q11EdgeS003G018082P02LogH4_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 4 2 = q11EdgeS003G018082P02LogH4 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH4 = N3.frac (587867700818728522634996) (5276087742703837884231275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47484789684334540958081475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (1 : Int) * (47484789684334540958081475 : Int) = (14721564664718819483689 : Int) * 4316799062212230996189225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH5) = N3.frac (14721564664718819483689) (47484789684334540958081475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47484789684334540958081475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5276087742703837884231275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47484789684334540958081475 + (14721564664718819483689 : Int) * 9) * (5276087742703837884231275 : Int) = (587867700818728522634996 : Int) * 9 * 47484789684334540958081475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH5)) = N3.frac (587867700818728522634996) (5276087742703837884231275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5276087742703837884231275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5276087742703837884231275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (587867700818728522634996 : Int) * 5276087742703837884231275 = (587867700818728522634996 : Int) * 5276087742703837884231275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH5)) = q11EdgeS003G018082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 4 1 q11EdgeS003G018082P02LogH5 q11EdgeS003G018082P02LogH4 q11EdgeS003G018082P02LogH5_exact hBridge32
theorem q11EdgeS003G018082P02LogH3_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 3 3 = q11EdgeS003G018082P02LogH3 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH3 = N3.frac (22836390946456691499183313136068342938265221073583) (159430674338973618560457992229590839378704941083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH4 = N3.frac (587867700818728522634996) (5276087742703837884231275) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5276087742703837884231275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22775810619853374080065427461370119911243563011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (587867700818728522634996 : Int) * (22775810619853374080065427461370119911243563011875 : Int) = (8654332371902488445412239242603289574522580244 : Int) * 4316799062212230996189225 * 5276087742703837884231275 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH4) = N3.frac (8654332371902488445412239242603289574522580244) (22775810619853374080065427461370119911243563011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22775810619853374080065427461370119911243563011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159430674338973618560457992229590839378704941083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22775810619853374080065427461370119911243563011875 + (8654332371902488445412239242603289574522580244 : Int) * 7) * (159430674338973618560457992229590839378704941083125 : Int) = (22836390946456691499183313136068342938265221073583 : Int) * 7 * 22775810619853374080065427461370119911243563011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH4)) = N3.frac (22836390946456691499183313136068342938265221073583) (159430674338973618560457992229590839378704941083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159430674338973618560457992229590839378704941083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159430674338973618560457992229590839378704941083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22836390946456691499183313136068342938265221073583 : Int) * 159430674338973618560457992229590839378704941083125 = (22836390946456691499183313136068342938265221073583 : Int) * 159430674338973618560457992229590839378704941083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH4)) = q11EdgeS003G018082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 3 2 q11EdgeS003G018082P02LogH4 q11EdgeS003G018082P02LogH3 q11EdgeS003G018082P02LogH4_exact hBridge32
theorem q11EdgeS003G018082P02LogH2_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 2 4 = q11EdgeS003G018082P02LogH2 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH2 = N3.frac (137982224500896045084852405037290511436389660376863741521360246378128153312) (688230185474344917482611133183703392952935140535862161446378380018954328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH3 = N3.frac (22836390946456691499183313136068342938265221073583) (159430674338973618560457992229590839378704941083125) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159430674338973618560457992229590839378704941083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (22836390946456691499183313136068342938265221073583 : Int) * (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) = (336187406027061588330178400549832845802632269691309232084570374337287687 : Int) * 4316799062212230996189225 * 159430674338973618560457992229590839378704941083125 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH3) = N3.frac (336187406027061588330178400549832845802632269691309232084570374337287687) (688230185474344917482611133183703392952935140535862161446378380018954328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688230185474344917482611133183703392952935140535862161446378380018954328125 + (336187406027061588330178400549832845802632269691309232084570374337287687 : Int) * 5) * (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) = (137982224500896045084852405037290511436389660376863741521360246378128153312 : Int) * 5 * 688230185474344917482611133183703392952935140535862161446378380018954328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH3)) = N3.frac (137982224500896045084852405037290511436389660376863741521360246378128153312) (688230185474344917482611133183703392952935140535862161446378380018954328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137982224500896045084852405037290511436389660376863741521360246378128153312 : Int) * 688230185474344917482611133183703392952935140535862161446378380018954328125 = (137982224500896045084852405037290511436389660376863741521360246378128153312 : Int) * 688230185474344917482611133183703392952935140535862161446378380018954328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH3)) = q11EdgeS003G018082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 2 3 q11EdgeS003G018082P02LogH3 q11EdgeS003G018082P02LogH2 q11EdgeS003G018082P02LogH3_exact hBridge32
theorem q11EdgeS003G018082P02LogH1_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 1 5 = q11EdgeS003G018082P02LogH1 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH1 = N3.frac (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343) (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH2 = N3.frac (137982224500896045084852405037290511436389660376863741521360246378128153312) (688230185474344917482611133183703392952935140535862161446378380018954328125) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688230185474344917482611133183703392952935140535862161446378380018954328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (137982224500896045084852405037290511436389660376863741521360246378128153312 : Int) * (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) = (2031314240571690565032507828498147267448116976161202545762001860136074327928009678594006875327968 : Int) * 4316799062212230996189225 * 688230185474344917482611133183703392952935140535862161446378380018954328125 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH2) = N3.frac (2031314240571690565032507828498147267448116976161202545762001860136074327928009678594006875327968) (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 + (2031314240571690565032507828498147267448116976161202545762001860136074327928009678594006875327968 : Int) * 3) * (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) = (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343 : Int) * 3 * 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH2)) = N3.frac (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343) (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343 : Int) * 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 = (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343 : Int) * 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH2)) = q11EdgeS003G018082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 1 4 q11EdgeS003G018082P02LogH2 q11EdgeS003G018082P02LogH1 q11EdgeS003G018082P02LogH2_exact hBridge32
theorem q11EdgeS003G018082P02LogH0_exact : hsum (q11EdgeS003G018082P02LogY ^ 2) 0 6 = q11EdgeS003G018082P02LogH0 := by
  have hBridge1 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt2 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge6 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge8 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P02LogH0 = N3.frac (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452) (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P02LogH1 = N3.frac (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343) (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125) := rfl
  have hInt19 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14721564664718819483689 : Int) * (992348453987839004806405325218305870891568429824066214687049970651228670179534790893782738621812343 : Int) * (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) = (14608921935315719982214018603115035660134542729361491635762660371889258947716808709372468211512502135364119339828707373327 : Int) * 4316799062212230996189225 * 2970951419241801942724118452169423170872360938543715036423863906373277787554820343645566195239453125 := rfl
  have hBridge23 : ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH1) = N3.frac (14608921935315719982214018603115035660134542729361491635762660371889258947716808709372468211512502135364119339828707373327) (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 + (14608921935315719982214018603115035660134542729361491635762660371889258947716808709372468211512502135364119339828707373327 : Int) * 1) * (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) = (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452 : Int) * 1 * 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH1)) = N3.frac (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452) (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452 : Int) * 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 = (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452 : Int) * 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P02LogY ^ 2) * q11EdgeS003G018082P02LogH1)) = q11EdgeS003G018082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 0 5 q11EdgeS003G018082P02LogH1 q11EdgeS003G018082P02LogH0 q11EdgeS003G018082P02LogH1_exact hBridge32
theorem q11EdgeS003G018082P02LogP0_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P02LogP0 := by
  have hBridge1 : q11EdgeS003G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P02LogP1_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P02LogP1 := by
  have hBridge1 : q11EdgeS003G018082P02LogP1 = N3.frac (14721564664718819483689) (4316799062212230996189225) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14721564664718819483689 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 1 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP0 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14721564664718819483689 : Int) * 4316799062212230996189225 = (14721564664718819483689 : Int) * 4316799062212230996189225 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP0 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 0 q11EdgeS003G018082P02LogP0 q11EdgeS003G018082P02LogP1 q11EdgeS003G018082P02LogP0_exact hBridge19
theorem q11EdgeS003G018082P02LogP2_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P02LogP2 := by
  have hBridge1 : q11EdgeS003G018082P02LogP2 = N3.frac (216724466177497727918258114981122920537048721) (18634754143516396974598986104757370836472006100625) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP1 = N3.frac (14721564664718819483689) (4316799062212230996189225) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18634754143516396974598986104757370836472006100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14721564664718819483689 : Int) * (14721564664718819483689 : Int) * (18634754143516396974598986104757370836472006100625 : Int) = (216724466177497727918258114981122920537048721 : Int) * 4316799062212230996189225 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP1 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (216724466177497727918258114981122920537048721) (18634754143516396974598986104757370836472006100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18634754143516396974598986104757370836472006100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18634754143516396974598986104757370836472006100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216724466177497727918258114981122920537048721 : Int) * 18634754143516396974598986104757370836472006100625 = (216724466177497727918258114981122920537048721 : Int) * 18634754143516396974598986104757370836472006100625 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP1 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 1 q11EdgeS003G018082P02LogP1 q11EdgeS003G018082P02LogP2 q11EdgeS003G018082P02LogP1_exact hBridge19
theorem q11EdgeS003G018082P02LogP3_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P02LogP3 := by
  have hBridge1 : q11EdgeS003G018082P02LogP3 = N3.frac (3190523243258699472142198006149521113025661527641879880225057811769) (80442489211287068277188314268225071903589821621074798091135135326890765625) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP2 = N3.frac (216724466177497727918258114981122920537048721) (18634754143516396974598986104757370836472006100625) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (18634754143516396974598986104757370836472006100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80442489211287068277188314268225071903589821621074798091135135326890765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216724466177497727918258114981122920537048721 : Int) * (14721564664718819483689 : Int) * (80442489211287068277188314268225071903589821621074798091135135326890765625 : Int) = (3190523243258699472142198006149521113025661527641879880225057811769 : Int) * 18634754143516396974598986104757370836472006100625 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP2 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (3190523243258699472142198006149521113025661527641879880225057811769) (80442489211287068277188314268225071903589821621074798091135135326890765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80442489211287068277188314268225071903589821621074798091135135326890765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80442489211287068277188314268225071903589821621074798091135135326890765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3190523243258699472142198006149521113025661527641879880225057811769 : Int) * 80442489211287068277188314268225071903589821621074798091135135326890765625 = (3190523243258699472142198006149521113025661527641879880225057811769 : Int) * 80442489211287068277188314268225071903589821621074798091135135326890765625 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP2 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 2 q11EdgeS003G018082P02LogP2 q11EdgeS003G018082P02LogP3 q11EdgeS003G018082P02LogP2_exact hBridge19
theorem q11EdgeS003G018082P02LogP4_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P02LogP4 := by
  have hBridge1 : q11EdgeS003G018082P02LogP4 = N3.frac (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841) (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP3 = N3.frac (3190523243258699472142198006149521113025661527641879880225057811769) (80442489211287068277188314268225071903589821621074798091135135326890765625) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (80442489211287068277188314268225071903589821621074798091135135326890765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3190523243258699472142198006149521113025661527641879880225057811769 : Int) * (14721564664718819483689 : Int) * (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 : Int) = (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841 : Int) * 80442489211287068277188314268225071903589821621074798091135135326890765625 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP3 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841) (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841 : Int) * 347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 = (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841 : Int) * 347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP3 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 3 q11EdgeS003G018082P02LogP3 q11EdgeS003G018082P02LogP4 q11EdgeS003G018082P02LogP3_exact hBridge19
theorem q11EdgeS003G018082P02LogP5_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P02LogP5 := by
  have hBridge1 : q11EdgeS003G018082P02LogP5 = N3.frac (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449) (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP4 = N3.frac (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841) (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46969494239921356630101006655044916327610532883956668723160970546292406947991968727735841 : Int) * (14721564664718819483689 : Int) * (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 : Int) = (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449 : Int) * 347254061989301525772948909993828682309756473336278380880711365679993507636277702504027217625390625 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP4 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449) (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449 : Int) * 1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 = (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449 : Int) * 1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP4 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 4 q11EdgeS003G018082P02LogP4 q11EdgeS003G018082P02LogP5 q11EdgeS003G018082P02LogP4_exact hBridge19
theorem q11EdgeS003G018082P02LogP6_exact : (q11EdgeS003G018082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P02LogP6 := by
  have hBridge1 : q11EdgeS003G018082P02LogP6 = N3.frac (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361) (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625) := rfl
  have hBridge2 : q11EdgeS003G018082P02LogP5 = N3.frac (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449) (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625) := rfl
  have hBridge3 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hInt4 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge8 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge10 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge9.trans hBridge8
  have hInt11 : (1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (691464446722140369503310827388551720101086408140383716004764431141274058061188696813605656828112135441600197449 : Int) * (14721564664718819483689 : Int) * (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 : Int) = (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361 : Int) * 1499026009144804755998579033674320279822943610140023954420403029634772972879311270910877338285252156047663707487977041015625 * 4316799062212230996189225 := rfl
  have hBridge15 : (q11EdgeS003G018082P02LogP5 * (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361) (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361 : Int) * 6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 = (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361 : Int) * 6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 := rfl
  have hBridge19 : (q11EdgeS003G018082P02LogP5 * (q11EdgeS003G018082P02LogY ^ 2)) = q11EdgeS003G018082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02LogY ^ 2) 5 q11EdgeS003G018082P02LogP5 q11EdgeS003G018082P02LogP6 q11EdgeS003G018082P02LogP5_exact hBridge19
def q11EdgeS003G018082P02LogPositive : QI := ⟨((697841246121 : Rat) / 549755813888), ((348920623061 : Rat) / 274877906944)⟩
theorem q11EdgeS003G018082P02LogPositive_exact : logPos q11EdgeS003G018082P02LogArgument q11EdgeS003G018082P02LogK = q11EdgeS003G018082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P02LogArgument q11EdgeS003G018082P02LogK q11EdgeS003G018082P02LogDown q11EdgeS003G018082P02LogUp q11EdgeS003G018082P02LogY q11EdgeS003G018082P02LogH0 q11EdgeS003G018082P02LogP6 q11EdgeS003G018082P02LogPositive
    q11EdgeS003G018082P02LogDown_exact q11EdgeS003G018082P02LogUp_exact q11EdgeS003G018082P02LogY_exact q11EdgeS003G018082P02LogH0_exact q11EdgeS003G018082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02LogDown = N3.frac (978179172659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P02LogUp = N3.frac (244544793165) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082P02LogY = N3.frac (-121332455117) (2077690800435) := rfl
  have hBridge7 : q11EdgeS003G018082P02LogH0 = N3.frac (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452) (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125) := rfl
  have hBridge8 : q11EdgeS003G018082P02LogP6 = N3.frac (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361) (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (978179172659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 978179172658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2077690800435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077690800434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-121332455117 : Int) * 1 < (0 : Int) * 2077690800435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121332455116 rfl
  have hBridge16 : q11EdgeS003G018082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082P02LogY) = N3.frac (121332455117) (2077690800435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-121332455117) (2077690800435))
  have hInt18 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-121332455117 : Int) * (12839609222396423076858945751150077429700874318371788657232544136136058026915157682057989695763114281654264727848076724951452 : Int) * (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) = (-1557861309696233274154331076691354620870256055969503015772677358829449798355990947425278790952426548642957771603262989224944403793979884 : Int) * 2077690800435 * 12825000300461107356876731732546962394040739775642427165596781475764168767967440873348617227551601779518900608508248017578125 := rfl
  have hBridge22 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0) = N3.frac (-1557861309696233274154331076691354620870256055969503015772677358829449798355990947425278790952426548642957771603262989224944403793979884) (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1557861309696233274154331076691354620870256055969503015772677358829449798355990947425278790952426548642957771603262989224944403793979884 : Int) * (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) = (-3115722619392466548308662153382709241740512111939006031545354717658899596711981894850557581904853097285915543206525978449888807587959768 : Int) * 1 * 26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) = N3.frac (-3115722619392466548308662153382709241740512111939006031545354717658899596711981894850557581904853097285915543206525978449888807587959768) (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13444724849963980925363804037303495643951118021861979560170840757695251290705870386772402473728697072383161573212387432355779506488787916923675586246395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121332455117 : Int) * (10179438565774010406709952896343259971096094321722690639724197454502329339350522280280579899404404712658276784999347634078250634909361 : Int) * (13444724849963980925363804037303495643951118021861979560170840757695251290705870386772402473728697072383161573212387432355779506488787916923675586246395263671875 : Int) = (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 2077690800435 * 6470994070508036376102165064069713280282510152588194376080876039928592942384368481024800314119362195636251081301711598275130717833041400898681640625 := rfl
  have hBridge32 : ((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) = N3.frac (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237) (13444724849963980925363804037303495643951118021861979560170840757695251290705870386772402473728697072383161573212387432355779506488787916923675586246395263671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2077690800435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-121332455117 : Int) * (-121332455117 : Int) * (4316799062212230996189225 : Int) = (14721564664718819483689 : Int) * 2077690800435 * 2077690800435 := rfl
  have hBridge37 : (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) = N3.frac (14721564664718819483689) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082P02LogY ^ 2) = (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogY) := pow_two q11EdgeS003G018082P02LogY
  have hBridge39 : (q11EdgeS003G018082P02LogY ^ 2) = N3.frac (14721564664718819483689) (4316799062212230996189225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4316799062212230996189225 - (14721564664718819483689 : Int) * 1) * (4316799062212230996189225 : Int) = (4302077497547512176705536 : Int) * 1 * 4316799062212230996189225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2)) = N3.frac (4302077497547512176705536) (4316799062212230996189225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13444724849963980925363804037303495643951118021861979560170840757695251290705870386772402473728697072383161573212387432355779506488787916923675586246395263671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4316799062212230996189225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13398874352077552808688034387807555642465548430054297792255193959355131625897121301070296470464065894580968325053347482306514902849350390030104369561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4302077497547512176705536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 4316799062212230996189225 * (13398874352077552808688034387807555642465548430054297792255193959355131625897121301070296470464065894580968325053347482306514902849350390030104369561600000000000 : Int) = (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 13444724849963980925363804037303495643951118021861979560170840757695251290705870386772402473728697072383161573212387432355779506488787916923675586246395263671875 * (4302077497547512176705536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))) = N3.frac (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237) (13398874352077552808688034387807555642465548430054297792255193959355131625897121301070296470464065894580968325053347482306514902849350390030104369561600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13398874352077552808688034387807555642465548430054297792255193959355131625897121301070296470464065894580968325053347482306514902849350390030104369561600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * (6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 : Int) = (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 1 * 13398874352077552808688034387807555642465548430054297792255193959355131625897121301070296470464065894580968325053347482306514902849350390030104369561600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2)))) = N3.frac (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237) (6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G018082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G018082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G018082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G018082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((244544793165 : Int) * 1099511627776 - (978179172659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (978179172659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (978179172659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (978179172659 : Int) = (1 : Int) * 1099511627776 * (978179172659 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) / q11EdgeS003G018082P02LogDown) = N3.frac (1) (978179172659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3115722619392466548308662153382709241740512111939006031545354717658899596711981894850557581904853097285915543206525978449888807587959768 : Int) * 6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 - (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375) * (103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000 : Int) = (-12063672152539329020424984872622754057779274750310837036166688051687165294491954638775415426435657906454720827396721738135811238491388191731727869414334748801733 : Int) * 26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 * 6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) = N3.frac (-12063672152539329020424984872622754057779274750310837036166688051687165294491954638775415426435657906454720827396721738135811238491388191731727869414334748801733) (103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12063672152539329020424984872622754057779274750310837036166688051687165294491954638775415426435657906454720827396721738135811238491388191731727869414334748801733 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000) * (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Int) = (6394636930502015361286579014732742034267009254961006215566738608179122571624625835024140164920819622898082858455064997478033498074932478919319422022367561654378123099631 : Int) * 103171332510997156626897864786118178446984722911418093000364993487034513519407834018241282822573307388273456102910775613760164751939998003231803645624320000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogK : Rat) * L2.lo)) = N3.frac (6394636930502015361286579014732742034267009254961006215566738608179122571624625835024140164920819622898082858455064997478033498074932478919319422022367561654378123099631) (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3115722619392466548308662153382709241740512111939006031545354717658899596711981894850557581904853097285915543206525978449888807587959768 : Int) * 6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 + (1235096272898033970037226275432752743868479581584416920164812204907249524138699506502651954811217309830713649774496405686079484826016796895650237 : Int) * 26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375) * (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) = (-60318360762696454897298898065882384556049957107631629434977876258230121091380217477450359772454288123872563209517894760776990920010465302417976140484951813872167 : Int) * 26646385139844153643895683955022262637702348498454056814034965198840236360810700016166223986312118036554994994502710394941396481396484375 * 6699437176038776404344017193903777821232774215027148896127596979677565812948560650535148235232032947290484162526673741153257451424675195015052184780800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) = N3.frac (-60318360762696454897298898065882384556049957107631629434977876258230121091380217477450359772454288123872563209517894760776990920010465302417976140484951813872167) (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (978179172659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60318360762696454897298898065882384556049957107631629434977876258230121091380217477450359772454288123872563209517894760776990920010465302417976140484951813872167 : Int) * 978179172659 + (1 : Int) * 515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000) * (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) = (-60318360762169090711908685336059162420446064383495852897147837768541414447429803361258447778318374943769297065497691791657505189006718550153012886622551813872167 : Int) * 515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 * 978179172659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) / q11EdgeS003G018082P02LogDown)) = N3.frac (-60318360762169090711908685336059162420446064383495852897147837768541414447429803361258447778318374943769297065497691791657505189006718550153012886622551813872167) (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60318360762169090711908685336059162420446064383495852897147837768541414447429803361258447778318374943769297065497691791657505189006718550153012886622551813872167 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000) * (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Int) = (6394636930507167259638609799421849255309189801991470220138569171841315862201126028066024681415487522592289107475686579244676911790550937558413446514247658433370467205649 : Int) * 515856662554985783134489323930590892234923614557090465001824967435172567597039170091206414112866536941367280514553878068800823759699990016159018228121600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) / q11EdgeS003G018082P02LogDown)) + ((q11EdgeS003G018082P02LogK : Rat) * L2.hi)) = N3.frac (6394636930507167259638609799421849255309189801991470220138569171841315862201126028066024681415487522592289107475686579244676911790550937558413446514247658433370467205649) (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1395682492242 : Int) * 5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 ≤ (6394636930502015361286579014732742034267009254961006215566738608179122571624625835024140164920819622898082858455064997478033498074932478919319422022367561654378123099631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 774028642796524066427488507998208777872291371340000761065517969835011524977044972208491816049993050174169383542621572208253294675058425570273871057329646278987434950656 rfl
  have hInt115 : (6394636930502015361286579014732742034267009254961006215566738608179122571624625835024140164920819622898082858455064997478033498074932478919319422022367561654378123099631 : Int) * 1099511627776 < ((1395682492242 : Int)+1) * 5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4263634077467008971995258796011467904109384552069085811217928977774095580462790673213445821770969224643870465232318643307379749853261789431279041326670353721012565049343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogK : Rat) * L2.lo))) = N3.frac (1395682492242) 1099511627776 := root129_rdn_cert (1395682492242 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1395682492244 : Int)-1) * 5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 < (6394636930507167259638609799421849255309189801991470220138569171841315862201126028066024681415487522592289107475686579244676911790550937558413446514247658433370467205649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1400938065710850976787599908272304517838216175279843157067811734339393124197883004449578195540836272290970694325662950901676062969138789550617462759616435328758132506623 rfl
  have hInt119 : (6394636930507167259638609799421849255309189801991470220138569171841315862201126028066024681415487522592289107475686579244676911790550937558413446514247658433370467205649 : Int) * 1099511627776 ≤ (1395682492244 : Int) * 5037662720263533038422747304009676681981675923409086572283446947609107105439835645421937637820962274818039848774940215515633044528320215001552912384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636724654552682061635147395737372164143459748129243415215635213269713981241952640972359442280126002527069154449277264613956981559181425450935449624383564671241867493376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) / q11EdgeS003G018082P02LogDown)) + ((q11EdgeS003G018082P02LogK : Rat) * L2.hi))) = N3.frac (1395682492244) 1099511627776 := root129_rup_cert (1395682492244 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082P02LogPositive.lo = N3.frac (697841246121) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G018082P02LogPositive.hi = N3.frac (348920623061) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1395682492242 : Int) * 549755813888 = (697841246121 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogK : Rat) * L2.lo))) = q11EdgeS003G018082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1395682492244 : Int) * 274877906944 = (348920623061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082P02LogY * q11EdgeS003G018082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082P02LogY) * q11EdgeS003G018082P02LogP6) / ((1 : Rat) - (q11EdgeS003G018082P02LogY ^ 2))))) + ((q11EdgeS003G018082P02LogUp - q11EdgeS003G018082P02LogDown) / q11EdgeS003G018082P02LogDown)) + ((q11EdgeS003G018082P02LogK : Rat) * L2.hi))) = q11EdgeS003G018082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082P02LogValue : QI := ⟨((697841246121 : Rat) / 549755813888), ((348920623061 : Rat) / 274877906944)⟩
theorem q11EdgeS003G018082P02LogValue_exact : logI q11EdgeS003G018082P02LogArgument = q11EdgeS003G018082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P02LogArgument q11EdgeS003G018082P02LogK q11EdgeS003G018082P02LogPositive q11EdgeS003G018082P02LogValue q11EdgeS003G018082P02LogK_exact q11EdgeS003G018082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02LogArgument = N3.frac (92050808830961887331291384332684238321152201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (92050808830961887331291384332684238321152201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92050808830961887331291384332684238321152200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P02LogPositive.lo = N3.frac (697841246121) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G018082P02LogPositive.hi = N3.frac (348920623061) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G018082P02LogValue.lo = N3.frac (697841246121) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G018082P02LogValue.hi = N3.frac (348920623061) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (697841246121 : Int) * 549755813888 = (697841246121 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G018082P02LogPositive.lo = q11EdgeS003G018082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (348920623061 : Int) * 274877906944 = (348920623061 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G018082P02LogPositive.hi = q11EdgeS003G018082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P02AtanMagnitude : Rat := ((9476096807321442971101 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082P02AtanReduced : Rat := ((1501465327350000000000 : Rat) / 9476096807321442971101)
def q11EdgeS003G018082P02AtanRatio : Rat := ((-3470235497921442971101 : Rat) / 39405852556635771884404)
def q11EdgeS003G018082P02AtanDown : Rat := ((-48413675045 : Rat) / 549755813888)
def q11EdgeS003G018082P02AtanUp : Rat := ((-96827350089 : Rat) / 1099511627776)
def q11EdgeS003G018082P02AtanIndex : Nat := 1
theorem q11EdgeS003G018082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P02AtanArgument = q11EdgeS003G018082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P02AtanArgument = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (9476096807321442971101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9476096807321442971101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P02AtanMagnitude = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9476096807321442971101 : Int) * 1501465327350000000000 = (9476096807321442971101 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P02AtanArgument = q11EdgeS003G018082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P02AtanMagnitude = q11EdgeS003G018082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P02AtanMagnitude = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (9476096807321442971101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7974631479971442971100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (9476096807321442971101 : Int) = (1501465327350000000000 : Int) * 1 * (9476096807321442971101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P02AtanMagnitude) = N3.frac (1501465327350000000000) (9476096807321442971101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P02AtanReduced = N3.frac (1501465327350000000000) (9476096807321442971101) := rfl
  have hInt14 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 9476096807321442971101 = (1501465327350000000000 : Int) * 9476096807321442971101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P02AtanMagnitude) = q11EdgeS003G018082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P02AtanIndex_exact : atIdx q11EdgeS003G018082P02AtanReduced = q11EdgeS003G018082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P02AtanReduced = N3.frac (1501465327350000000000) (9476096807321442971101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9476096807321442971101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9476096807321442971100 rfl
  have hInt12 : (1 : Int) * 9476096807321442971101 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2535625811478557028899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9476096807321442971101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9476096807321442971100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1501465327350000000000 : Int) * 8 < (3 : Int) * 9476096807321442971101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16416567803164328913302 rfl
  have hBridge25 : q11EdgeS003G018082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P02AtanIndex]
theorem q11EdgeS003G018082P02AtanRatio_exact : (q11EdgeS003G018082P02AtanReduced - (q11EdgeS003G018082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P02AtanReduced * ((q11EdgeS003G018082P02AtanIndex : Rat) / 4)) = q11EdgeS003G018082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P02AtanReduced = N3.frac (1501465327350000000000) (9476096807321442971101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37904387229285771884404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 4 - (1 : Int) * 9476096807321442971101) * (37904387229285771884404 : Int) = (-3470235497921442971101 : Int) * 9476096807321442971101 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P02AtanReduced - ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3470235497921442971101) (37904387229285771884404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (1 : Int) * (9476096807321442971101 : Int) = (375366331837500000000 : Int) * 9476096807321442971101 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P02AtanReduced * ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (375366331837500000000) (9476096807321442971101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9476096807321442971101 + (375366331837500000000 : Int) * 1) * (9476096807321442971101 : Int) = (9851463139158942971101 : Int) * 1 * 9476096807321442971101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P02AtanReduced * ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9851463139158942971101) (9476096807321442971101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37904387229285771884404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9476096807321442971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39405852556635771884404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9851463139158942971101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3470235497921442971101 : Int) * 9476096807321442971101 * (39405852556635771884404 : Int) = (-3470235497921442971101 : Int) * 37904387229285771884404 * (9851463139158942971101 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P02AtanReduced - ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P02AtanReduced * ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3470235497921442971101) (39405852556635771884404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P02AtanRatio = N3.frac (-3470235497921442971101) (39405852556635771884404) := rfl
  have hInt35 : (39405852556635771884404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39405852556635771884404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3470235497921442971101 : Int) * 39405852556635771884404 = (-3470235497921442971101 : Int) * 39405852556635771884404 := rfl
  have hBridge38 : ((q11EdgeS003G018082P02AtanReduced - ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P02AtanReduced * ((q11EdgeS003G018082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P02AtanDown_exact : rdn q11EdgeS003G018082P02AtanRatio = q11EdgeS003G018082P02AtanDown := by
  have hBridge1 : q11EdgeS003G018082P02AtanRatio = N3.frac (-3470235497921442971101) (39405852556635771884404) := rfl
  have hInt2 : 0 < (39405852556635771884404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-96827350090 : Int) * 39405852556635771884404 ≤ (-3470235497921442971101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10629811138550882094984 rfl
  have hInt4 : (-3470235497921442971101 : Int) * 1099511627776 < ((-96827350090 : Int)+1) * 39405852556635771884404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28776041418084889789419 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P02AtanRatio) = N3.frac (-96827350090) 1099511627776 := root129_rdn_cert (-96827350090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96827350090 : Int) * 549755813888 = (-48413675045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P02AtanRatio) = q11EdgeS003G018082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P02AtanUp_exact : rup q11EdgeS003G018082P02AtanRatio = q11EdgeS003G018082P02AtanUp := by
  have hBridge1 : q11EdgeS003G018082P02AtanRatio = N3.frac (-3470235497921442971101) (39405852556635771884404) := rfl
  have hInt2 : 0 < (39405852556635771884404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-96827350089 : Int)-1) * 39405852556635771884404 < (-3470235497921442971101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10629811138550882094983 rfl
  have hInt4 : (-3470235497921442971101 : Int) * 1099511627776 ≤ (-96827350089 : Int) * 39405852556635771884404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28776041418084889789420 rfl
  have hBridge5 : (rup q11EdgeS003G018082P02AtanRatio) = N3.frac (-96827350089) 1099511627776 := root129_rup_cert (-96827350089 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P02AtanUp = N3.frac (-96827350089) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-96827350089 : Int) * 1099511627776 = (-96827350089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P02AtanRatio) = q11EdgeS003G018082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P02AtanH0 : Rat := ((1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G018082P02AtanH1 : Rat := ((1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G018082P02AtanH2 : Rat := ((19026296872925299711407894260276168230582228902049529593480759516201278637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G018082P02AtanH3 : Rat := ((8988841040169650276417999090125748440636282325839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G018082P02AtanH4 : Rat := ((3303451048557964528673759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G018082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P02AtanP1 : Rat := ((2343883931362855752025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G018082P02AtanP2 : Rat := ((5493791883700996294016300717327628291600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G018082P02AtanP3 : Rat := ((12876810518458440007664525053915024019418150719115285775335015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G018082P02AtanP4 : Rat := ((30181749261418941189651064505307791440946025151282324147399990827753394165924500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G018082P02AtanP5 : Rat := ((70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G018082P02AtanP6 : Rat := ((165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G018082P02AtanH6_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 6 0 = q11EdgeS003G018082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P02AtanH5_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 5 1 = q11EdgeS003G018082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2343883931362855752025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH6)) = q11EdgeS003G018082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 5 0 q11EdgeS003G018082P02AtanH6 q11EdgeS003G018082P02AtanH5 q11EdgeS003G018082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9cb82d0c6f97e0b : q11EdgeS003G018082P02AtanH4 = N3.frac (3303451048557964528673759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanH4_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 4 2 = q11EdgeS003G018082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH4 = N3.frac (3303451048557964528673759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9cb82d0c6f97e0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2343883931362855752025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2343883931362855752025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH5) = N3.frac (-2343883931362855752025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2343883931362855752025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303451048557964528673759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH5)) = N3.frac (3303451048557964528673759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303451048557964528673759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303451048557964528673759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH5)) = q11EdgeS003G018082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 4 1 q11EdgeS003G018082P02AtanH5 q11EdgeS003G018082P02AtanH4 q11EdgeS003G018082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c3333691703e834d : q11EdgeS003G018082P02AtanH3 = N3.frac (8988841040169650276417999090125748440636282325839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanH3_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 3 3 = q11EdgeS003G018082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH3 = N3.frac (8988841040169650276417999090125748440636282325839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3333691703e834d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH4 = N3.frac (3303451048557964528673759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9cb82d0c6f97e0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2343883931362855752025 : Int) * (3303451048557964528673759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7742905830758789995328687472321820497828611975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH4) = N3.frac (-7742905830758789995328687472321820497828611975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7742905830758789995328687472321820497828611975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988841040169650276417999090125748440636282325839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH4)) = N3.frac (8988841040169650276417999090125748440636282325839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988841040169650276417999090125748440636282325839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988841040169650276417999090125748440636282325839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH4)) = q11EdgeS003G018082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 3 2 q11EdgeS003G018082P02AtanH4 q11EdgeS003G018082P02AtanH3 q11EdgeS003G018082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6de1a190da9fcd0a : q11EdgeS003G018082P02AtanH2 = N3.frac (19026296872925299711407894260276168230582228902049529593480759516201278637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanH2_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 2 4 = q11EdgeS003G018082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH2 = N3.frac (19026296872925299711407894260276168230582228902049529593480759516201278637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6de1a190da9fcd0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH3 = N3.frac (8988841040169650276417999090125748440636282325839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c3333691703e834d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2343883931362855752025 : Int) * (8988841040169650276417999090125748440636282325839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21068800075628621472249797991149264722449033761356387485951526434073975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH3) = N3.frac (-21068800075628621472249797991149264722449033761356387485951526434073975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21068800075628621472249797991149264722449033761356387485951526434073975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19026296872925299711407894260276168230582228902049529593480759516201278637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH3)) = N3.frac (19026296872925299711407894260276168230582228902049529593480759516201278637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19026296872925299711407894260276168230582228902049529593480759516201278637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19026296872925299711407894260276168230582228902049529593480759516201278637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH3)) = q11EdgeS003G018082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 2 3 q11EdgeS003G018082P02AtanH3 q11EdgeS003G018082P02AtanH2 q11EdgeS003G018082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_835fde3fefae0641 : q11EdgeS003G018082P02AtanH1 = N3.frac (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanH1_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 1 5 = q11EdgeS003G018082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH1 = N3.frac (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_835fde3fefae0641
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH2 = N3.frac (19026296872925299711407894260276168230582228902049529593480759516201278637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6de1a190da9fcd0a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2343883931362855752025 : Int) * (19026296872925299711407894260276168230582228902049529593480759516201278637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-8919086302757792043400823246327973856249715841034198730424477342427892938107454435619040397985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH2) = N3.frac (-8919086302757792043400823246327973856249715841034198730424477342427892938107454435619040397985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-8919086302757792043400823246327973856249715841034198730424477342427892938107454435619040397985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH2)) = N3.frac (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH2)) = q11EdgeS003G018082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 1 4 q11EdgeS003G018082P02AtanH2 q11EdgeS003G018082P02AtanH1 q11EdgeS003G018082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f6dd11de8c76813 : q11EdgeS003G018082P02AtanH0 = N3.frac (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanH0_exact : hsum (-q11EdgeS003G018082P02AtanDown ^ 2) 0 6 = q11EdgeS003G018082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge8 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (-2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P02AtanH0 = N3.frac (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f6dd11de8c76813
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P02AtanH1 = N3.frac (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_835fde3fefae0641
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2343883931362855752025 : Int) * (1918475465641500915117732044430103817054784443004226699151476348465903187746767416874163155236191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4496683816630986459493105975708268741850599035712629154912886177269979362972920501866427324943007741032595901801536775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH1) = N3.frac (-4496683816630986459493105975708268741850599035712629154912886177269979362972920501866427324943007741032595901801536775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4496683816630986459493105975708268741850599035712629154912886177269979362972920501866427324943007741032595901801536775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH1)) = N3.frac (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P02AtanDown ^ 2)) * q11EdgeS003G018082P02AtanH1)) = q11EdgeS003G018082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P02AtanDown ^ 2) 0 5 q11EdgeS003G018082P02AtanH1 q11EdgeS003G018082P02AtanH0 q11EdgeS003G018082P02AtanH1_exact hBridge33
theorem q11EdgeS003G018082P02AtanP0_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf89c493783b9590 : q11EdgeS003G018082P02AtanP1 = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP1_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP1 = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf89c493783b9590
  have hBridge2 : q11EdgeS003G018082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP0 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2343883931362855752025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2343883931362855752025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP0 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 0 q11EdgeS003G018082P02AtanP0 q11EdgeS003G018082P02AtanP1 q11EdgeS003G018082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ee99e891b6efb0b : q11EdgeS003G018082P02AtanP2 = N3.frac (5493791883700996294016300717327628291600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP2_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP2 = N3.frac (5493791883700996294016300717327628291600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ee99e891b6efb0b
  have hBridge2 : q11EdgeS003G018082P02AtanP1 = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf89c493783b9590
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2343883931362855752025 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5493791883700996294016300717327628291600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP1 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (5493791883700996294016300717327628291600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5493791883700996294016300717327628291600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5493791883700996294016300717327628291600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP1 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 1 q11EdgeS003G018082P02AtanP1 q11EdgeS003G018082P02AtanP2 q11EdgeS003G018082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87fd4a45660756e4 : q11EdgeS003G018082P02AtanP3 = N3.frac (12876810518458440007664525053915024019418150719115285775335015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP3_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP3 = N3.frac (12876810518458440007664525053915024019418150719115285775335015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87fd4a45660756e4
  have hBridge2 : q11EdgeS003G018082P02AtanP2 = N3.frac (5493791883700996294016300717327628291600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ee99e891b6efb0b
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5493791883700996294016300717327628291600625 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12876810518458440007664525053915024019418150719115285775335015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP2 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (12876810518458440007664525053915024019418150719115285775335015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12876810518458440007664525053915024019418150719115285775335015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12876810518458440007664525053915024019418150719115285775335015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP2 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 2 q11EdgeS003G018082P02AtanP2 q11EdgeS003G018082P02AtanP3 q11EdgeS003G018082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7200fa170310d84b : q11EdgeS003G018082P02AtanP4 = N3.frac (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP4_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP4 = N3.frac (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7200fa170310d84b
  have hBridge2 : q11EdgeS003G018082P02AtanP3 = N3.frac (12876810518458440007664525053915024019418150719115285775335015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_87fd4a45660756e4
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12876810518458440007664525053915024019418150719115285775335015625 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP3 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP3 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 3 q11EdgeS003G018082P02AtanP3 q11EdgeS003G018082P02AtanP4 q11EdgeS003G018082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ec8c96d0a8b75f1b : q11EdgeS003G018082P02AtanP5 = N3.frac (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP5_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP5 = N3.frac (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec8c96d0a8b75f1b
  have hBridge2 : q11EdgeS003G018082P02AtanP4 = N3.frac (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7200fa170310d84b
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30181749261418941189651064505307791440946025151282324147399990827753394165924500390625 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP4 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP4 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 4 q11EdgeS003G018082P02AtanP4 q11EdgeS003G018082P02AtanP5 q11EdgeS003G018082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_236eb94a9140b4a1 : q11EdgeS003G018082P02AtanP6 = N3.frac (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanP6_exact : (q11EdgeS003G018082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P02AtanP6 = N3.frac (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_236eb94a9140b4a1
  have hBridge2 : q11EdgeS003G018082P02AtanP5 = N3.frac (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ec8c96d0a8b75f1b
  have hBridge3 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-48413675045 : Int) * (-48413675045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2343883931362855752025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P02AtanDown ^ 2) = (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanDown) := pow_two q11EdgeS003G018082P02AtanDown
  have hBridge10 : (q11EdgeS003G018082P02AtanDown ^ 2) = N3.frac (2343883931362855752025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70742517114262595839139311814985481725947967057808811947127226052313210036502144306111942765487640634765625 : Int) * (2343883931362855752025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P02AtanP5 * (q11EdgeS003G018082P02AtanDown ^ 2)) = N3.frac (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P02AtanP5 * (q11EdgeS003G018082P02AtanDown ^ 2)) = q11EdgeS003G018082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P02AtanDown ^ 2) 5 q11EdgeS003G018082P02AtanP5 q11EdgeS003G018082P02AtanP6 q11EdgeS003G018082P02AtanP5_exact hBridge19
def q11EdgeS003G018082P02AtanSeries : QI := ⟨((-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305 : Rat) / (9009 * 2 ^ 507)), ((-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G018082P02AtanShifted : QI := ⟨((282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G018082P02AtanPositive : QI := ⟨((2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G018082P02AtanValue : QI := ⟨((1554330138771 : Rat) / 1099511627776), ((1554330138773 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_829cca6fdec995a2 : q11EdgeS003G018082P02AtanSeries.lo = N3.frac (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e35a2b30911aa417 : q11EdgeS003G018082P02AtanSeries.hi = N3.frac (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanSeries_exact : atser q11EdgeS003G018082P02AtanRatio = q11EdgeS003G018082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P02AtanRatio q11EdgeS003G018082P02AtanDown q11EdgeS003G018082P02AtanUp q11EdgeS003G018082P02AtanH0 q11EdgeS003G018082P02AtanP6 q11EdgeS003G018082P02AtanSeries
    q11EdgeS003G018082P02AtanDown_exact q11EdgeS003G018082P02AtanUp_exact q11EdgeS003G018082P02AtanH0_exact q11EdgeS003G018082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02AtanDown = N3.frac (-48413675045) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082P02AtanUp = N3.frac (-96827350089) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082P02AtanH0 = N3.frac (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f6dd11de8c76813
  have hBridge7 : q11EdgeS003G018082P02AtanP6 = N3.frac (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_236eb94a9140b4a1
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-48413675045 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48413675044 rfl
  have hBridge11 : q11EdgeS003G018082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-48413675045 : Int) * (1743061095005856955563506880545861290741045997087970861461929822887836272646471364535579109611712770760022968724286366457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-84387993437195431018404626975368960749581268146415037565246584083886108787070286808523264353631898209452329684553798345172985965565 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) = N3.frac (-84387993437195431018404626975368960749581268146415037565246584083886108787070286808523264353631898209452329684553798345172985965565) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P02AtanDown) = N3.frac (48413675045) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-48413675045) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (48413675045 : Int) * (165812249128281918549343280900082446533111110365041166935853469864368152531149581304775691007937503058934564447042704218994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) = N3.frac (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat)) = N3.frac (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-84387993437195431018404626975368960749581268146415037565246584083886108787070286808523264353631898209452329684553798345172985965565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) - (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat))) = N3.frac (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-84387993437195431018404626975368960749581268146415037565246584083886108787070286808523264353631898209452329684553798345172985965565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8027580347777225323797063399650746680162628130092234384080008249749219960890070069577217411073614788763951487057735593296432840977783203125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-331561178428004598259107427001502743118636462447244781174020330480431173661509185761537378998685279739285659632696228745257900952317441837751434920458930055 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) + (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat))) = N3.frac (-331561178428004598259107427001502743118636462447244781174020330480431173661509185761537378998685279739285659632696228745257900952317441837751434920458930055) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-96827350089 : Int) * 549755813888 - (-48413675045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G018082P02AtanUp - q11EdgeS003G018082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-331561178428004598259107427001502743118636462447244781174020330480431173661509185761537378998685279739285659632696228745257900952317441837751434920458930055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) + (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P02AtanUp - q11EdgeS003G018082P02AtanDown)) = N3.frac (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P02AtanSeries.lo = N3.frac (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_829cca6fdec995a2
  have hBridge53 : q11EdgeS003G018082P02AtanSeries.hi = N3.frac (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e35a2b30911aa417
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) - (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat))) = q11EdgeS003G018082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P02AtanDown * q11EdgeS003G018082P02AtanH0) + (((-q11EdgeS003G018082P02AtanDown) * q11EdgeS003G018082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P02AtanUp - q11EdgeS003G018082P02AtanDown)) = q11EdgeS003G018082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1dce265d9cf6ef02 : q11EdgeS003G018082P02AtanShifted.lo = N3.frac (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc266689d32854e4 : q11EdgeS003G018082P02AtanShifted.hi = N3.frac (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanShifted_exact : atanS q11EdgeS003G018082P02AtanReduced = q11EdgeS003G018082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P02AtanReduced q11EdgeS003G018082P02AtanRatio q11EdgeS003G018082P02AtanIndex q11EdgeS003G018082P02AtanSeries q11EdgeS003G018082P02AtanShifted
    q11EdgeS003G018082P02AtanIndex_exact q11EdgeS003G018082P02AtanRatio_exact q11EdgeS003G018082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P02AtanSeries.lo = N3.frac (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_829cca6fdec995a2
  have hBridge9 : q11EdgeS003G018082P02AtanSeries.hi = N3.frac (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e35a2b30911aa417
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-331561178428015724485469446235801525848508378382143486576608638317287508552943338180403172635801713762617407662793455582018962973849750693669030127978461305 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P02AtanSeries.lo) = N3.frac (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-331561178424571513213966219236302937278401277480388199061316628686230716502175082490660026890327877678433731023299392707358395060512621181880498865487693703 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P02AtanSeries.hi) = N3.frac (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P02AtanShifted.lo = N3.frac (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dce265d9cf6ef02
  have hBridge21 : q11EdgeS003G018082P02AtanShifted.hi = N3.frac (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc266689d32854e4
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P02AtanSeries.lo) = q11EdgeS003G018082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P02AtanSeries.hi) = q11EdgeS003G018082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_23f21ebba450c7b0 : q11EdgeS003G018082P02AtanPositive.lo = N3.frac (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3301737486b7fb83 : q11EdgeS003G018082P02AtanPositive.hi = N3.frac (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G018082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P02AtanPositive_exact : atanP q11EdgeS003G018082P02AtanMagnitude = q11EdgeS003G018082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P02AtanMagnitude q11EdgeS003G018082P02AtanReduced q11EdgeS003G018082P02AtanShifted q11EdgeS003G018082P02AtanPositive
    q11EdgeS003G018082P02AtanReduced_exact q11EdgeS003G018082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02AtanMagnitude = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (9476096807321442971101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7974631479971442971100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P02AtanShifted.lo = N3.frac (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1dce265d9cf6ef02
  have hBridge24 : q11EdgeS003G018082P02AtanShifted.hi = N3.frac (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc266689d32854e4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (282842601707948913783588840528125012190618172149912102367538818679348700585646013918097825610873080380691020345170177892721442977787999482599415577884871624472284908505549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P02AtanShifted.hi) = N3.frac (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (282842601706306585865034219379037157733961715988266419674798445044812865058696737706765155635278978175028683048443157182770859292634392202918508777552053942425173494314547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P02AtanShifted.lo) = N3.frac (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P02AtanPositive.lo = N3.frac (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23f21ebba450c7b0
  have hBridge46 : q11EdgeS003G018082P02AtanPositive.hi = N3.frac (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3301737486b7fb83
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P02AtanShifted.hi) = q11EdgeS003G018082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P02AtanShifted.lo) = q11EdgeS003G018082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P02AtanValue_exact : atanI q11EdgeS003G018082P02AtanArgument = q11EdgeS003G018082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P02AtanArgument q11EdgeS003G018082P02AtanMagnitude q11EdgeS003G018082P02AtanPositive q11EdgeS003G018082P02AtanValue
    q11EdgeS003G018082P02AtanMagnitude_exact q11EdgeS003G018082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02AtanArgument = N3.frac (9476096807321442971101) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (9476096807321442971101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9476096807321442971101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P02AtanPositive.lo = N3.frac (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_23f21ebba450c7b0
  have hBridge10 : q11EdgeS003G018082P02AtanPositive.hi = N3.frac (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3301737486b7fb83
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1554330138771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 985907153045851182093972064075098888622341740290505440094747552674064987977813761278805429344334962943986289671205230895737625209550998566709762052240551962030907857043456 rfl
  have hInt13 : (2544473435701779715363502056428100385383775481894512526280872109869554760618541199535101142614210824830084959390895873671027240550011328570025556587473397924292964082234931 : Int) * 1099511627776 < ((1554330138771 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 814018139101142354707103740290125767280961982414692966183021730478893347703931420907680182335600983819462082967050914106828186815710323822049802465135448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P02AtanPositive.lo) = N3.frac (1554330138771) 1099511627776 := root129_rdn_cert (1554330138771 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1554330138773 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 991740513866013037312144758543101473257551013143920925918474269278871463411896088482710666249049789956667028680052509169859405873515920461945944732315942237953751030693887 rfl
  have hInt17 : (2544473435703422043291056304037923207524437317077984332253129002117616588176879322162198604268213652946679724746022574114795066098356216574719292447932522218283873319012813 : Int) * 1099511627776 ≤ (1554330138773 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 808184778280980499488931045822123182645752709561277480359295013874086872269849093703774945430886156806781343958203635832706406151745401926813619785060057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G018082P02AtanPositive.hi) = N3.frac (1554330138773) 1099511627776 := root129_rup_cert (1554330138773 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P02AtanValue.lo = N3.frac (1554330138771) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082P02AtanValue.hi = N3.frac (1554330138773) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1554330138771 : Int) * 1099511627776 = (1554330138771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P02AtanPositive.lo) = q11EdgeS003G018082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1554330138773 : Int) * 1099511627776 = (1554330138773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P02AtanPositive.hi) = q11EdgeS003G018082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P02 : EV := ⟨⟨((-289520418353 : Rat) / 1099511627776), ((-144760209175 : Rat) / 549755813888)⟩, ⟨((697841246121 : Rat) / 1099511627776), ((348920623061 : Rat) / 549755813888)⟩, ⟨((1554330138771 : Rat) / 1099511627776), ((1554330138773 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082P02AtU_exact : edge q11EdgeS003G018082P02U q11EdgeS003G018082Y = q11EdgeS003G018082P02 := by
  refine q11Edge082_exact q11EdgeS003G018082P02U q11EdgeS003G018082Y q11EdgeS003G018082P02LogArgument q11EdgeS003G018082P02AtanArgument q11EdgeS003G018082P02LogValue q11EdgeS003G018082P02AtanValue q11EdgeS003G018082P02
    q11EdgeS003G018082P02LogArgument_exact q11EdgeS003G018082P02AtanArgument_exact q11EdgeS003G018082P02LogValue_exact q11EdgeS003G018082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P02U = N3.frac (9476096807321442971101) (5085978456903348245000) := rfl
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
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (9476096807321442971101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9476096807321442971101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P02LogValue.lo = N3.frac (697841246121) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G018082P02LogValue.hi = N3.frac (348920623061) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (697841246121 : Int) * (1099511627776 : Int) = (697841246121 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) = N3.frac (697841246121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (348920623061 : Int) * (549755813888 : Int) = (348920623061 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) = N3.frac (348920623061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P02AtanValue.lo = N3.frac (1554330138771) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082P02AtanValue.hi = N3.frac (1554330138773) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((697841246121 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-401670381655 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) - (1 : Rat)) = N3.frac (-401670381655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1118418490396693818632908570624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9476096807321442971101 : Int) * (-401670381655 : Int) * (1118418490396693818632908570624000 : Int) = (-761253484239306199293491161110431 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) - (1 : Rat))) = N3.frac (-761253484239306199293491161110431) (1118418490396693818632908570624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (1554330138771 : Int) * (8737644456224170458069598208 : Int) = (3646520016593391315135703125 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.lo) = N3.frac (3646520016593391315135703125) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1118418490396693818632908570624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1118418490396693818632908570624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-761253484239306199293491161110431 : Int) * 8737644456224170458069598208 + (3646520016593391315135703125 : Int) * 1118418490396693818632908570624000) * (1118418490396693818632908570624000 : Int) = (-294498922115352110956121161110431 : Int) * 1118418490396693818632908570624000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.lo)) = N3.frac (-294498922115352110956121161110431) (1118418490396693818632908570624000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((348920623061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-200835190827 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) - (1 : Rat)) = N3.frac (-200835190827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9476096807321442971101 : Int) * (-200835190827 : Int) * (2796046225991734546582271426560000 : Int) = (-1903133710593527449830067181290527 : Int) * 5085978456903348245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1903133710593527449830067181290527) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (1554330138773 : Int) * (8737644456224170458069598208 : Int) = (3646520016598083394283671875 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.hi) = N3.frac (3646520016598083394283671875) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1903133710593527449830067181290527 : Int) * 8737644456224170458069598208 + (3646520016598083394283671875 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (-736247305282140763659292181290527 : Int) * 2796046225991734546582271426560000 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.hi)) = N3.frac (-736247305282140763659292181290527) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1118418490396693818632908570624000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-289520418353 : Int) * 1118418490396693818632908570624000 ≤ (-294498922115352110956121161110431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53262541886254336650589759340544 rfl
  have hInt80 : (-294498922115352110956121161110431 : Int) * 1099511627776 < ((-289520418353 : Int)+1) * 1118418490396693818632908570624000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1065155948510439481982318811283455 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.lo))) = N3.frac (-289520418353) 1099511627776 := root129_rdn_cert (-289520418353 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-289520418350 : Int)-1) * 2796046225991734546582271426560000 < (-736247305282140763659292181290527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1401481801646468138747738663682047 rfl
  have hInt84 : (-736247305282140763659292181290527 : Int) * 1099511627776 ≤ (-289520418350 : Int) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394564424345266407834532762877952 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.hi))) = N3.frac (-289520418350) 1099511627776 := root129_rup_cert (-289520418350 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P02.g.lo = N3.frac (-289520418353) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-289520418353 : Int) * 1099511627776 = (-289520418353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.lo))) = q11EdgeS003G018082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P02.g.hi = N3.frac (-144760209175) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-289520418350 : Int) * 549755813888 = (-144760209175 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P02AtanValue.hi))) = q11EdgeS003G018082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P02.l.lo = N3.frac (697841246121) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (697841246121 : Int) * 1099511627776 = (697841246121 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.lo) = q11EdgeS003G018082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P02.l.hi = N3.frac (348920623061) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (348920623061 : Int) * 549755813888 = (348920623061 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P02LogValue.hi) = q11EdgeS003G018082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P02.a.lo = N3.frac (1554330138771) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1554330138771 : Int) * 1099511627776 = (1554330138771 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082P02AtanValue.lo = q11EdgeS003G018082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P02.a.hi = N3.frac (1554330138773) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1554330138773 : Int) * 1099511627776 = (1554330138773 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082P02AtanValue.hi = q11EdgeS003G018082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P02_exact : edge (q11EdgeS003G018082X - pinnedEdge 2) q11EdgeS003G018082Y = q11EdgeS003G018082P02 := by
  rw [q11EdgeS003G018082P02U_exact]
  exact q11EdgeS003G018082P02AtU_exact

end Li2Lean.P0.Q11Data
end
