/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082P00U : Rat := ((10775799897624007530279 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082P00LogArgument : Rat := ((116524084783832747962807230560370897101817841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082P00AtanArgument : Rat := ((10775799897624007530279 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082P00U_exact : q11EdgeS001G032082X - pinnedEdge 0 = q11EdgeS001G032082P00U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (8 : Int) * 5015492509685138605000) * (5015492509685138605000 : Int) = (10775799897624007530279 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 0) = N3.frac (10775799897624007530279) (5015492509685138605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P00U = N3.frac (10775799897624007530279) (5015492509685138605000) := rfl
  have hInt9 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10775799897624007530279 : Int) * 5015492509685138605000 = (10775799897624007530279 : Int) * 5015492509685138605000 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 0) = q11EdgeS001G032082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P00LogArgument_exact : q11EdgeS001G032082P00U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P00LogArgument := by
  have hBridge1 : q11EdgeS001G032082P00U = N3.frac (10775799897624007530279) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10775799897624007530279 : Int) * (10775799897624007530279 : Int) * (25155165114707730163477834798061346025000000 : Int) = (116117863433633571170404730560370897101817841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082P00U * q11EdgeS001G032082P00U) = N3.frac (116117863433633571170404730560370897101817841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00U ^ 2) = (q11EdgeS001G032082P00U * q11EdgeS001G032082P00U) := pow_two q11EdgeS001G032082P00U
  have hBridge8 : (q11EdgeS001G032082P00U ^ 2) = N3.frac (116117863433633571170404730560370897101817841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((116117863433633571170404730560370897101817841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P00U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P00LogArgument = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 = (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082P00U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P00AtanArgument_exact : q11EdgeS001G032082P00U / q11EdgeS001G032082Y = q11EdgeS001G032082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P00U = N3.frac (10775799897624007530279) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10775799897624007530279 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (10775799897624007530279 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P00U / q11EdgeS001G032082Y) = N3.frac (10775799897624007530279) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P00AtanArgument = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10775799897624007530279 : Int) * 637354964050000000000 = (10775799897624007530279 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P00U / q11EdgeS001G032082Y) = q11EdgeS001G032082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P00LogK : Int := 2
def q11EdgeS001G032082P00LogDown : Rat := ((318323258741 : Rat) / 274877906944)
def q11EdgeS001G032082P00LogUp : Rat := ((1273293034965 : Rat) / 1099511627776)
def q11EdgeS001G032082P00LogY : Rat := ((43445351797 : Rat) / 593201165685)
theorem q11EdgeS001G032082P00LogK_exact : logRed q11EdgeS001G032082P00LogArgument = q11EdgeS001G032082P00LogK := by
  have hBridge1 : q11EdgeS001G032082P00LogArgument = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10178776456160052252398546987623148994103761 : Int) * 116524084783832747962807230560370897101817841 + (-47150261402172281699448751090257867987136067 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P00LogArgument.num = (116524084783832747962807230560370897101817841 : Int) ∧ q11EdgeS001G032082P00LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (10178776456160052252398546987623148994103761) (-47150261402172281699448751090257867987136067) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116524084783832747962807230560370897101817841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116524084783832747962807230560370897101817841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116524084783832747962807230560370897101817841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116524084783832747962807230560370897101817841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P00LogArgument / pow2z (2 : Int)) = N3.frac (116524084783832747962807230560370897101817841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100620660458830920653911339192245384100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100620660458830920653911339192245384099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116524084783832747962807230560370897101817841 : Int) * 3 ≤ (4 : Int) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52910387483825438727223665087868845094546477 rfl
  have hBridge42 : (q11EdgeS001G032082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100620660458830920653911339192245384100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100620660458830920653911339192245384099999999 rfl
  have hInt45 : (2 : Int) * 100620660458830920653911339192245384100000000 ≤ (116524084783832747962807230560370897101817841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148330933433836402580599013296621923105453523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G032082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116524084783832747962807230560370897101817841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G032082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G032082P00LogDown_exact : rdn (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK) = q11EdgeS001G032082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogArgument = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116524084783832747962807230560370897101817841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK) = N3.frac (116524084783832747962807230560370897101817841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273293034964 : Int) * 100620660458830920653911339192245384100000000 ≤ (116524084783832747962807230560370897101817841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73606065976285422468172336208225494147951616 rfl
  have hInt18 : (116524084783832747962807230560370897101817841 : Int) * 1099511627776 < ((1273293034964 : Int)+1) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27014594482545498185739002984019889952048383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK)) = N3.frac (1273293034964) 1099511627776 := root129_rdn_cert (1273293034964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P00LogDown = N3.frac (318323258741) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273293034964 : Int) * 274877906944 = (318323258741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK)) = q11EdgeS001G032082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P00LogUp_exact : rup (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK) = q11EdgeS001G032082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G032082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogArgument = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116524084783832747962807230560370897101817841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (116524084783832747962807230560370897101817841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK) = N3.frac (116524084783832747962807230560370897101817841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100620660458830920653911339192245384100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273293034965 : Int)-1) * 100620660458830920653911339192245384100000000 < (116524084783832747962807230560370897101817841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73606065976285422468172336208225494147951615 rfl
  have hInt18 : (116524084783832747962807230560370897101817841 : Int) * 1099511627776 ≤ (1273293034965 : Int) * 100620660458830920653911339192245384100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27014594482545498185739002984019889952048384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK)) = N3.frac (1273293034965) 1099511627776 := root129_rup_cert (1273293034965 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P00LogUp = N3.frac (1273293034965) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273293034965 : Int) * 1099511627776 = (1273293034965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P00LogArgument / pow2z q11EdgeS001G032082P00LogK)) = q11EdgeS001G032082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P00LogY_exact : logCoordinate q11EdgeS001G032082P00LogDown = q11EdgeS001G032082P00LogY := by
  have hBridge1 : q11EdgeS001G032082P00LogDown = N3.frac (318323258741) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318323258741 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43445351797 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P00LogDown - (1 : Rat)) = N3.frac (43445351797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318323258741 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593201165685 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P00LogDown + (1 : Rat)) = N3.frac (593201165685) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43445351797 : Int) * 274877906944 * (593201165685 : Int) = (43445351797 : Int) * 274877906944 * (593201165685 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P00LogDown - (1 : Rat)) / (q11EdgeS001G032082P00LogDown + (1 : Rat))) = N3.frac (43445351797) (593201165685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P00LogDown = ((q11EdgeS001G032082P00LogDown - (1 : Rat)) / (q11EdgeS001G032082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P00LogDown = N3.frac (43445351797) (593201165685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt23 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43445351797 : Int) * 593201165685 = (43445351797 : Int) * 593201165685 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P00LogDown = q11EdgeS001G032082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P00LogH0 : Rat := ((138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756 : Rat) / 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375)
def q11EdgeS001G032082P00LogH1 : Rat := ((131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509 : Rat) / 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375)
def q11EdgeS001G032082P00LogH2 : Rat := ((224532468918368626498210011777572898795464759310789499916102305065596576 : Rat) / 1118359535724705102882262598253677877738996693171136455467690544369234375)
def q11EdgeS001G032082P00LogH3 : Rat := ((455927107297561436484614841516796822709308818989 : Rat) / 3178172412787346547550518583269894557584144749375)
def q11EdgeS001G032082P00LogH4 : Rat := ((143990790370568772476828 : Rat) / 1290254617556823678903825)
def q11EdgeS001G032082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P00LogP1 : Rat := ((1887498592765091129209 : Rat) / 351887622970042821519225)
def q11EdgeS001G032082P00LogP2 : Rat := ((3562650937690199322852719583450302732965681 : Rat) / 123824899199507008346124100646879008737044600625)
def q11EdgeS001G032082P00LogP3 : Rat := ((6724498631403483582978758935266947295745095098118763665733676329 : Rat) / 43572449443819679333075166165727709522298572461213108654585345884515625)
def q11EdgeS001G032082P00LogP4 : Rat := ((12692481703824856498032388979221294090501861828961171957495848262578407410013523793761 : Rat) / 15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625)
def q11EdgeS001G032082P00LogP5 : Rat := ((23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049 : Rat) / 5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625)
def q11EdgeS001G032082P00LogP6 : Rat := ((45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241 : Rat) / 1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625)
theorem q11EdgeS001G032082P00LogH6_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 6 0 = q11EdgeS001G032082P00LogH6 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P00LogH5_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 5 1 = q11EdgeS001G032082P00LogH5 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 351887622970042821519225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH6)) = q11EdgeS001G032082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 5 0 q11EdgeS001G032082P00LogH6 q11EdgeS001G032082P00LogH5 q11EdgeS001G032082P00LogH6_exact hBridge32
theorem q11EdgeS001G032082P00LogH4_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 4 2 = q11EdgeS001G032082P00LogH4 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH4 = N3.frac (143990790370568772476828) (1290254617556823678903825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3870763852670471036711475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (1 : Int) * (3870763852670471036711475 : Int) = (1887498592765091129209 : Int) * 351887622970042821519225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH5) = N3.frac (1887498592765091129209) (3870763852670471036711475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3870763852670471036711475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1290254617556823678903825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3870763852670471036711475 + (1887498592765091129209 : Int) * 9) * (1290254617556823678903825 : Int) = (143990790370568772476828 : Int) * 9 * 3870763852670471036711475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH5)) = N3.frac (143990790370568772476828) (1290254617556823678903825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1290254617556823678903825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1290254617556823678903825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143990790370568772476828 : Int) * 1290254617556823678903825 = (143990790370568772476828 : Int) * 1290254617556823678903825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH5)) = q11EdgeS001G032082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 4 1 q11EdgeS001G032082P00LogH5 q11EdgeS001G032082P00LogH4 q11EdgeS001G032082P00LogH5_exact hBridge32
theorem q11EdgeS001G032082P00LogH3_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 3 3 = q11EdgeS001G032082P00LogH3 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH3 = N3.frac (455927107297561436484614841516796822709308818989) (3178172412787346547550518583269894557584144749375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH4 = N3.frac (143990790370568772476828) (1290254617556823678903825) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1290254617556823678903825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454024630398192363935788369038556365369163535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (143990790370568772476828 : Int) * (454024630398192363935788369038556365369163535625 : Int) = (271782414195581792689496068320065334306469052 : Int) * 351887622970042821519225 * 1290254617556823678903825 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH4) = N3.frac (271782414195581792689496068320065334306469052) (454024630398192363935788369038556365369163535625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454024630398192363935788369038556365369163535625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3178172412787346547550518583269894557584144749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 454024630398192363935788369038556365369163535625 + (271782414195581792689496068320065334306469052 : Int) * 7) * (3178172412787346547550518583269894557584144749375 : Int) = (455927107297561436484614841516796822709308818989 : Int) * 7 * 454024630398192363935788369038556365369163535625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH4)) = N3.frac (455927107297561436484614841516796822709308818989) (3178172412787346547550518583269894557584144749375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3178172412787346547550518583269894557584144749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3178172412787346547550518583269894557584144749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (455927107297561436484614841516796822709308818989 : Int) * 3178172412787346547550518583269894557584144749375 = (455927107297561436484614841516796822709308818989 : Int) * 3178172412787346547550518583269894557584144749375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH4)) = q11EdgeS001G032082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 3 2 q11EdgeS001G032082P00LogH4 q11EdgeS001G032082P00LogH3 q11EdgeS001G032082P00LogH4_exact hBridge32
theorem q11EdgeS001G032082P00LogH2_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 2 4 = q11EdgeS001G032082P00LogH2 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH2 = N3.frac (224532468918368626498210011777572898795464759310789499916102305065596576) (1118359535724705102882262598253677877738996693171136455467690544369234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH3 = N3.frac (455927107297561436484614841516796822709308818989) (3178172412787346547550518583269894557584144749375) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3178172412787346547550518583269894557584144749375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (455927107297561436484614841516796822709308818989 : Int) * (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) = (860561773427605921757492126837323247665420676562208822564196191749701 : Int) * 351887622970042821519225 * 3178172412787346547550518583269894557584144749375 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH3) = N3.frac (860561773427605921757492126837323247665420676562208822564196191749701) (1118359535724705102882262598253677877738996693171136455467690544369234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1118359535724705102882262598253677877738996693171136455467690544369234375 + (860561773427605921757492126837323247665420676562208822564196191749701 : Int) * 5) * (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) = (224532468918368626498210011777572898795464759310789499916102305065596576 : Int) * 5 * 1118359535724705102882262598253677877738996693171136455467690544369234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH3)) = N3.frac (224532468918368626498210011777572898795464759310789499916102305065596576) (1118359535724705102882262598253677877738996693171136455467690544369234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224532468918368626498210011777572898795464759310789499916102305065596576 : Int) * 1118359535724705102882262598253677877738996693171136455467690544369234375 = (224532468918368626498210011777572898795464759310789499916102305065596576 : Int) * 1118359535724705102882262598253677877738996693171136455467690544369234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH3)) = q11EdgeS001G032082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 2 3 q11EdgeS001G032082P00LogH3 q11EdgeS001G032082P00LogH2 q11EdgeS001G032082P00LogH3_exact hBridge32
theorem q11EdgeS001G032082P00LogH1_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 1 5 = q11EdgeS001G032082P00LogH1 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH1 = N3.frac (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509) (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH2 = N3.frac (224532468918368626498210011777572898795464759310789499916102305065596576) (1118359535724705102882262598253677877738996693171136455467690544369234375) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1118359535724705102882262598253677877738996693171136455467690544369234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (224532468918368626498210011777572898795464759310789499916102305065596576 : Int) * (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) = (423804719113492345641184635040106120981930667665471680129084554007379128184626077149083988384 : Int) * 351887622970042821519225 * 1118359535724705102882262598253677877738996693171136455467690544369234375 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH2) = N3.frac (423804719113492345641184635040106120981930667665471680129084554007379128184626077149083988384) (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 + (423804719113492345641184635040106120981930667665471680129084554007379128184626077149083988384 : Int) * 3) * (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) = (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509 : Int) * 3 * 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH2)) = N3.frac (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509) (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509 : Int) * 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 = (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509 : Int) * 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH2)) = q11EdgeS001G032082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 1 4 q11EdgeS001G032082P00LogH2 q11EdgeS001G032082P00LogH1 q11EdgeS001G032082P00LogH2_exact hBridge32
theorem q11EdgeS001G032082P00LogH0_exact : hsum (q11EdgeS001G032082P00LogY ^ 2) 0 6 = q11EdgeS001G032082P00LogH0 := by
  have hBridge1 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt2 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge6 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge8 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P00LogH0 = N3.frac (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756) (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P00LogH1 = N3.frac (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509) (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375) := rfl
  have hInt19 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1887498592765091129209 : Int) * (131602764269795880616250577637937876077119411584782203804950992733866749223043176622244948441509 : Int) * (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) = (248400032363235740312777026243418136119741786348179296085836693963633251289770755009690783467736649887038105497936381 : Int) * 351887622970042821519225 * 393536878652047164811828179008693309868412442751350196374465724539578110284575651635287593359375 := rfl
  have hBridge23 : ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH1) = N3.frac (248400032363235740312777026243418136119741786348179296085836693963633251289770755009690783467736649887038105497936381) (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 + (248400032363235740312777026243418136119741786348179296085836693963633251289770755009690783467736649887038105497936381 : Int) * 1) * (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) = (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756 : Int) * 1 * 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH1)) = N3.frac (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756) (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756 : Int) * 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 = (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756 : Int) * 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P00LogY ^ 2) * q11EdgeS001G032082P00LogH1)) = q11EdgeS001G032082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 0 5 q11EdgeS001G032082P00LogH1 q11EdgeS001G032082P00LogH0 q11EdgeS001G032082P00LogH1_exact hBridge32
theorem q11EdgeS001G032082P00LogP0_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P00LogP0 := by
  have hBridge1 : q11EdgeS001G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P00LogP1_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P00LogP1 := by
  have hBridge1 : q11EdgeS001G032082P00LogP1 = N3.frac (1887498592765091129209) (351887622970042821519225) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1887498592765091129209 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 1 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP0 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1887498592765091129209 : Int) * 351887622970042821519225 = (1887498592765091129209 : Int) * 351887622970042821519225 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP0 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 0 q11EdgeS001G032082P00LogP0 q11EdgeS001G032082P00LogP1 q11EdgeS001G032082P00LogP0_exact hBridge19
theorem q11EdgeS001G032082P00LogP2_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P00LogP2 := by
  have hBridge1 : q11EdgeS001G032082P00LogP2 = N3.frac (3562650937690199322852719583450302732965681) (123824899199507008346124100646879008737044600625) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP1 = N3.frac (1887498592765091129209) (351887622970042821519225) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123824899199507008346124100646879008737044600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1887498592765091129209 : Int) * (1887498592765091129209 : Int) * (123824899199507008346124100646879008737044600625 : Int) = (3562650937690199322852719583450302732965681 : Int) * 351887622970042821519225 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP1 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (3562650937690199322852719583450302732965681) (123824899199507008346124100646879008737044600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123824899199507008346124100646879008737044600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123824899199507008346124100646879008737044600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3562650937690199322852719583450302732965681 : Int) * 123824899199507008346124100646879008737044600625 = (3562650937690199322852719583450302732965681 : Int) * 123824899199507008346124100646879008737044600625 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP1 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 1 q11EdgeS001G032082P00LogP1 q11EdgeS001G032082P00LogP2 q11EdgeS001G032082P00LogP1_exact hBridge19
theorem q11EdgeS001G032082P00LogP3_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P00LogP3 := by
  have hBridge1 : q11EdgeS001G032082P00LogP3 = N3.frac (6724498631403483582978758935266947295745095098118763665733676329) (43572449443819679333075166165727709522298572461213108654585345884515625) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP2 = N3.frac (3562650937690199322852719583450302732965681) (123824899199507008346124100646879008737044600625) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (123824899199507008346124100646879008737044600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43572449443819679333075166165727709522298572461213108654585345884515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3562650937690199322852719583450302732965681 : Int) * (1887498592765091129209 : Int) * (43572449443819679333075166165727709522298572461213108654585345884515625 : Int) = (6724498631403483582978758935266947295745095098118763665733676329 : Int) * 123824899199507008346124100646879008737044600625 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP2 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (6724498631403483582978758935266947295745095098118763665733676329) (43572449443819679333075166165727709522298572461213108654585345884515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43572449443819679333075166165727709522298572461213108654585345884515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43572449443819679333075166165727709522298572461213108654585345884515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6724498631403483582978758935266947295745095098118763665733676329 : Int) * 43572449443819679333075166165727709522298572461213108654585345884515625 = (6724498631403483582978758935266947295745095098118763665733676329 : Int) * 43572449443819679333075166165727709522298572461213108654585345884515625 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP2 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 2 q11EdgeS001G032082P00LogP2 q11EdgeS001G032082P00LogP3 q11EdgeS001G032082P00LogP2_exact hBridge19
theorem q11EdgeS001G032082P00LogP4_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P00LogP4 := by
  have hBridge1 : q11EdgeS001G032082P00LogP4 = N3.frac (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761) (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP3 = N3.frac (6724498631403483582978758935266947295745095098118763665733676329) (43572449443819679333075166165727709522298572461213108654585345884515625) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (43572449443819679333075166165727709522298572461213108654585345884515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6724498631403483582978758935266947295745095098118763665733676329 : Int) * (1887498592765091129209 : Int) * (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 : Int) = (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761 : Int) * 43572449443819679333075166165727709522298572461213108654585345884515625 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP3 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761) (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761 : Int) * 15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 = (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761 : Int) * 15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP3 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 3 q11EdgeS001G032082P00LogP3 q11EdgeS001G032082P00LogP4 q11EdgeS001G032082P00LogP3_exact hBridge19
theorem q11EdgeS001G032082P00LogP5_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P00LogP5 := by
  have hBridge1 : q11EdgeS001G032082P00LogP5 = N3.frac (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049) (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP4 = N3.frac (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761) (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12692481703824856498032388979221294090501861828961171957495848262578407410013523793761 : Int) * (1887498592765091129209 : Int) * (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 : Int) = (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049 : Int) * 15332605661768071356304993987351687397470614652650007650953210046996549751347103310465750390625 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP4 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049) (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049 : Int) * 5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 = (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049 : Int) * 5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP4 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 4 q11EdgeS001G032082P00LogP4 q11EdgeS001G032082P00LogP5 q11EdgeS001G032082P00LogP4_exact hBridge19
theorem q11EdgeS001G032082P00LogP6_exact : (q11EdgeS001G032082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P00LogP6 := by
  have hBridge1 : q11EdgeS001G032082P00LogP6 = N3.frac (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241) (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625) := rfl
  have hBridge2 : q11EdgeS001G032082P00LogP5 = N3.frac (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049) (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625) := rfl
  have hBridge3 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hInt4 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge8 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge10 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge9.trans hBridge8
  have hInt11 : (5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23957041354666082813882116721118491623008531508743105000680094513838913775148327324910485857841793119065049 : Int) * (1887498592765091129209 : Int) * (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 : Int) = (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241 : Int) * 5395354160256587002479623001864402709839433070234590381787959557128559569766479665223496807508437392930306199697265625 * 351887622970042821519225 := rfl
  have hBridge15 : (q11EdgeS001G032082P00LogP5 * (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241) (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241 : Int) * 1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 = (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241 : Int) * 1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 := rfl
  have hBridge19 : (q11EdgeS001G032082P00LogP5 * (q11EdgeS001G032082P00LogY ^ 2)) = q11EdgeS001G032082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00LogY ^ 2) 5 q11EdgeS001G032082P00LogP5 q11EdgeS001G032082P00LogP6 q11EdgeS001G032082P00LogP5_exact hBridge19
def q11EdgeS001G032082P00LogPositive : QI := ⟨((1685589522597 : Rat) / 1099511627776), ((1685589522599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P00LogPositive_exact : logPos q11EdgeS001G032082P00LogArgument q11EdgeS001G032082P00LogK = q11EdgeS001G032082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P00LogArgument q11EdgeS001G032082P00LogK q11EdgeS001G032082P00LogDown q11EdgeS001G032082P00LogUp q11EdgeS001G032082P00LogY q11EdgeS001G032082P00LogH0 q11EdgeS001G032082P00LogP6 q11EdgeS001G032082P00LogPositive
    q11EdgeS001G032082P00LogDown_exact q11EdgeS001G032082P00LogUp_exact q11EdgeS001G032082P00LogY_exact q11EdgeS001G032082P00LogH0_exact q11EdgeS001G032082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00LogDown = N3.frac (318323258741) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G032082P00LogUp = N3.frac (1273293034965) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P00LogY = N3.frac (43445351797) (593201165685) := rfl
  have hBridge7 : q11EdgeS001G032082P00LogH0 = N3.frac (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756) (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375) := rfl
  have hBridge8 : q11EdgeS001G032082P00LogP6 = N3.frac (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241) (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318323258741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318323258740 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593201165685 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593201165684 rfl
  have hInt15 : (0 : Int) * 593201165685 ≤ (43445351797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43445351797 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G032082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43445351797 : Int) * (138729156812282302137289767407429754355331857255702665761976798660263328875296082162412775509517629735098230564394420756 : Int) * (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) = (6027137022210783706831598937144090309532685481155389298459789083946978607645546632081839522338179345614930545222333472008458698532 : Int) * 593201165685 * 138480756779919066396976990381186336219212115469354486465890961966299695624006311407403084726049893085211192458896484375 := rfl
  have hBridge21 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0) = N3.frac (6027137022210783706831598937144090309532685481155389298459789083946978607645546632081839522338179345614930545222333472008458698532) (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6027137022210783706831598937144090309532685481155389298459789083946978607645546632081839522338179345614930545222333472008458698532 : Int) * (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) = (12054274044421567413663197874288180619065370962310778596919578167893957215291093264163679044676358691229861090444666944016917397064 : Int) * 1 * 82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) = N3.frac (12054274044421567413663197874288180619065370962310778596919578167893957215291093264163679044676358691229861090444666944016917397064) (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1126227026657891263390729928670812604436912790306144195855102971858151355594928512649724723989204602673152123914085640188366144586865325961742794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43445351797 : Int) * (45218881843747323763906077726296586466764085320078650876356956098561062489963732834677887457195610530811570889049852525734916241 : Int) * (1126227026657891263390729928670812604436912790306144195855102971858151355594928512649724723989204602673152123914085640188366144586865325961742794189453125 : Int) = (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 593201165685 * 1898558350534221882849451145159060114123269822188741601098870018411756478905221510479750978423272621949773780161896008375956879399140869140625 := rfl
  have hBridge31 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) = N3.frac (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077) (1126227026657891263390729928670812604436912790306144195855102971858151355594928512649724723989204602673152123914085640188366144586865325961742794189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593201165685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43445351797 : Int) * (43445351797 : Int) * (351887622970042821519225 : Int) = (1887498592765091129209 : Int) * 593201165685 * 593201165685 := rfl
  have hBridge36 : (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) = N3.frac (1887498592765091129209) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G032082P00LogY ^ 2) = (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogY) := pow_two q11EdgeS001G032082P00LogY
  have hBridge38 : (q11EdgeS001G032082P00LogY ^ 2) = N3.frac (1887498592765091129209) (351887622970042821519225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 351887622970042821519225 - (1887498592765091129209 : Int) * 1) * (351887622970042821519225 : Int) = (350000124377277730390016 : Int) * 1 * 351887622970042821519225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2)) = N3.frac (350000124377277730390016) (351887622970042821519225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1126227026657891263390729928670812604436912790306144195855102971858151355594928512649724723989204602673152123914085640188366144586865325961742794189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (351887622970042821519225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1120186030074923201039334833985686154273358178577736487799356925321191820712687060387388108163234003110045281653014362825361674825341305723289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350000124377277730390016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 351887622970042821519225 * (1120186030074923201039334833985686154273358178577736487799356925321191820712687060387388108163234003110045281653014362825361674825341305723289600000000000 : Int) = (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 1126227026657891263390729928670812604436912790306144195855102971858151355594928512649724723989204602673152123914085640188366144586865325961742794189453125 * (350000124377277730390016 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))) = N3.frac (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077) (1120186030074923201039334833985686154273358178577736487799356925321191820712687060387388108163234003110045281653014362825361674825341305723289600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1120186030074923201039334833985686154273358178577736487799356925321191820712687060387388108163234003110045281653014362825361674825341305723289600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * (560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 : Int) = (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 1 * 1120186030074923201039334833985686154273358178577736487799356925321191820712687060387388108163234003110045281653014362825361674825341305723289600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2)))) = N3.frac (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077) (560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G032082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G032082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G032082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G032082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273293034965 : Int) * 274877906944 - (318323258741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273293034964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318323258741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1273293034964 : Int) = (1 : Int) * 1099511627776 * (318323258741 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) / q11EdgeS001G032082P00LogDown) = N3.frac (1) (1273293034964) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((12054274044421567413663197874288180619065370962310778596919578167893957215291093264163679044676358691229861090444666944016917397064 : Int) * 560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 - (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875) * (43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000 : Int) = (6328496122237857613685012838681157002905957024923263471868496250402575369585358238889157574413874345742228491154765627313824568981496236676006604194668607 : Int) * 82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 * 560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) = N3.frac (6328496122237857613685012838681157002905957024923263471868496250402575369585358238889157574413874345742228491154765627313824568981496236676006604194668607) (43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G032082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6328496122237857613685012838681157002905957024923263471868496250402575369585358238889157574413874345742228491154765627313824568981496236676006604194668607 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000) * (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Int) = (645658572586097009336334741138097526892417050383383388926008049399517803483322912059816820622441543244788297696814427037771943902510719339962315510175830930103111 : Int) * 43127162157884543240014391108448916939524289875242854780275241624865885097438451824914442164284509119736743343641052968776424480775640270346649600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogK : Rat) * L2.lo)) = N3.frac (645658572586097009336334741138097526892417050383383388926008049399517803483322912059816820622441543244788297696814427037771943902510719339962315510175830930103111) (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((12054274044421567413663197874288180619065370962310778596919578167893957215291093264163679044676358691229861090444666944016917397064 : Int) * 560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 + (1964550229568578465700157717685381077008794934935740335032470307450069965362575154773900861754637078555306605192974898051522432056573835077 : Int) * 82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875) * (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) = (1265699224447632030884073279952974965438896114721824565257695270882834074002541109932764682197541905294987741052972628906204857423159234226108663313054093 : Int) * 82146946346788957186643663654242767138430962588695902266051074630514979130221237396668622798157615463616900401026275979998388671875 * 560093015037461600519667416992843077136679089288868243899678462660595910356343530193694054081617001555022640826507181412680837412670652861644800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) = N3.frac (1265699224447632030884073279952974965438896114721824565257695270882834074002541109932764682197541905294987741052972628906204857423159234226108663313054093) (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273293034964 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1265699224447632030884073279952974965438896114721824565257695270882834074002541109932764682197541905294987741052972628906204857423159234226108663313054093 : Int) * 1273293034964 + (1 : Int) * 8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000) * (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) = (1265699224454406145086167204671002076544187568222703371447882440153654585809332478617611198802918108448922722828388535436034562514437892072093943313054093 : Int) * 8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 * 1273293034964 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) / q11EdgeS001G032082P00LogDown)) = N3.frac (1265699224454406145086167204671002076544187568222703371447882440153654585809332478617611198802918108448922722828388535436034562514437892072093943313054093) (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G032082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1265699224454406145086167204671002076544187568222703371447882440153654585809332478617611198802918108448922722828388535436034562514437892072093943313054093 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000) * (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Int) = (645658572586430731131569873061824308789829253492828225051495984263933655719864461253651099819664132113462262612007259734117859237256572168302315132560138923664569 : Int) * 8625432431576908648002878221689783387904857975048570956055048324973177019487690364982888432856901823947348668728210593755284896155128054069329920000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) / q11EdgeS001G032082P00LogDown)) + ((q11EdgeS001G032082P00LogK : Rat) * L2.hi)) = N3.frac (645658572586430731131569873061824308789829253492828225051495984263933655719864461253651099819664132113462262612007259734117859237256572168302315132560138923664569) (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685589522597 : Int) * 421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 ≤ (645658572586097009336334741138097526892417050383383388926008049399517803483322912059816820622441543244788297696814427037771943902510719339962315510175830930103111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105559562143752800720261612508377664730667412896982282601523192370762213517900573093703103291760813052221255907637675544226222811498339786431757931039655131611136 rfl
  have hInt114 : (645658572586097009336334741138097526892417050383383388926008049399517803483322912059816820622441543244788297696814427037771943902510719339962315510175830930103111 : Int) * 1099511627776 < ((1685589522597 : Int)+1) * 421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315604130804338441858003925660068789756874480415936221112102214122068695636771808008976995968830096320207878307606982353981047508576272228672242068960344868388863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogK : Rat) * L2.lo))) = N3.frac (1685589522597) 1099511627776 := root129_rdn_cert (1685589522597 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685589522599 : Int)-1) * 421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 < (645658572586430731131569873061824308789829253492828225051495984263933655719864461253651099819664132113462262612007259734117859237256572168302315132560138923664569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51326863498970420260932314649752493155145967596872043910433337856020247132737054916886229223699362215377392580125514521111527044870216550323566171126868207468543 rfl
  have hInt118 : (645658572586430731131569873061824308789829253492828225051495984263933655719864461253651099819664132113462262612007259734117859237256572168302315132560138923664569 : Int) * 1099511627776 ≤ (1685589522599 : Int) * 421163692948091242578265538168446454487541893312918503713625406492830909154672381102680099260590909372429134215244657898207270320074612015104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369836829449120822317333223518693961332395925716046459803192068636810662021935326185793870036891547157051741635119143377095743275204395464780433828873131792531456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) / q11EdgeS001G032082P00LogDown)) + ((q11EdgeS001G032082P00LogK : Rat) * L2.hi))) = N3.frac (1685589522599) 1099511627776 := root129_rup_cert (1685589522599 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G032082P00LogPositive.lo = N3.frac (1685589522597) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G032082P00LogPositive.hi = N3.frac (1685589522599) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685589522597 : Int) * 1099511627776 = (1685589522597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogK : Rat) * L2.lo))) = q11EdgeS001G032082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685589522599 : Int) * 1099511627776 = (1685589522599 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G032082P00LogY * q11EdgeS001G032082P00LogP6) / ((1 : Rat) - (q11EdgeS001G032082P00LogY ^ 2))))) + ((q11EdgeS001G032082P00LogUp - q11EdgeS001G032082P00LogDown) / q11EdgeS001G032082P00LogDown)) + ((q11EdgeS001G032082P00LogK : Rat) * L2.hi))) = q11EdgeS001G032082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G032082P00LogValue : QI := ⟨((1685589522597 : Rat) / 1099511627776), ((1685589522599 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G032082P00LogValue_exact : logI q11EdgeS001G032082P00LogArgument = q11EdgeS001G032082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P00LogArgument q11EdgeS001G032082P00LogK q11EdgeS001G032082P00LogPositive q11EdgeS001G032082P00LogValue q11EdgeS001G032082P00LogK_exact q11EdgeS001G032082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00LogArgument = N3.frac (116524084783832747962807230560370897101817841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (116524084783832747962807230560370897101817841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116524084783832747962807230560370897101817840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P00LogPositive.lo = N3.frac (1685589522597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P00LogPositive.hi = N3.frac (1685589522599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G032082P00LogValue.lo = N3.frac (1685589522597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P00LogValue.hi = N3.frac (1685589522599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1685589522597 : Int) * 1099511627776 = (1685589522597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P00LogPositive.lo = q11EdgeS001G032082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1685589522599 : Int) * 1099511627776 = (1685589522599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G032082P00LogPositive.hi = q11EdgeS001G032082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P00AtanMagnitude : Rat := ((10775799897624007530279 : Rat) / 637354964050000000000)
def q11EdgeS001G032082P00AtanReduced : Rat := ((637354964050000000000 : Rat) / 10775799897624007530279)
def q11EdgeS001G032082P00AtanRatio : Rat := ((637354964050000000000 : Rat) / 10775799897624007530279)
def q11EdgeS001G032082P00AtanDown : Rat := ((8129085551 : Rat) / 137438953472)
def q11EdgeS001G032082P00AtanUp : Rat := ((65032684409 : Rat) / 1099511627776)
def q11EdgeS001G032082P00AtanIndex : Nat := 0
theorem q11EdgeS001G032082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P00AtanArgument = q11EdgeS001G032082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P00AtanArgument = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (10775799897624007530279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775799897624007530279 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P00AtanMagnitude = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775799897624007530279 : Int) * 637354964050000000000 = (10775799897624007530279 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082P00AtanArgument = q11EdgeS001G032082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P00AtanMagnitude = q11EdgeS001G032082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P00AtanMagnitude = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (10775799897624007530279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10138444933574007530278 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (10775799897624007530279 : Int) = (637354964050000000000 : Int) * 1 * (10775799897624007530279 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P00AtanMagnitude) = N3.frac (637354964050000000000) (10775799897624007530279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P00AtanReduced = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hInt14 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 10775799897624007530279 = (637354964050000000000 : Int) * 10775799897624007530279 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P00AtanMagnitude) = q11EdgeS001G032082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P00AtanIndex_exact : atIdx q11EdgeS001G032082P00AtanReduced = q11EdgeS001G032082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P00AtanReduced = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10775799897624007530279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10775799897624007530278 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 10775799897624007530279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676960185224007530278 rfl
  have hBridge13 : q11EdgeS001G032082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P00AtanIndex]
theorem q11EdgeS001G032082P00AtanRatio_exact : (q11EdgeS001G032082P00AtanReduced - (q11EdgeS001G032082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P00AtanReduced * ((q11EdgeS001G032082P00AtanIndex : Rat) / 4)) = q11EdgeS001G032082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P00AtanReduced = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 10775799897624007530279) * (10775799897624007530279 : Int) = (637354964050000000000 : Int) * 10775799897624007530279 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P00AtanReduced - ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (10775799897624007530279) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10775799897624007530279 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P00AtanReduced * ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P00AtanReduced * ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (10775799897624007530279 : Int) = (637354964050000000000 : Int) * 10775799897624007530279 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P00AtanReduced - ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P00AtanReduced * ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (10775799897624007530279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P00AtanRatio = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hInt35 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10775799897624007530279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 10775799897624007530279 = (637354964050000000000 : Int) * 10775799897624007530279 := rfl
  have hBridge38 : ((q11EdgeS001G032082P00AtanReduced - ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P00AtanReduced * ((q11EdgeS001G032082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P00AtanDown_exact : rdn q11EdgeS001G032082P00AtanRatio = q11EdgeS001G032082P00AtanDown := by
  have hBridge1 : q11EdgeS001G032082P00AtanRatio = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hInt2 : 0 < (10775799897624007530279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65032684408 : Int) * 10775799897624007530279 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7788670691950288810168 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((65032684408 : Int)+1) * 10775799897624007530279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2987129205673718720110 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P00AtanRatio) = N3.frac (65032684408) 1099511627776 := root129_rdn_cert (65032684408 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65032684408 : Int) * 137438953472 = (8129085551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P00AtanRatio) = q11EdgeS001G032082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P00AtanUp_exact : rup q11EdgeS001G032082P00AtanRatio = q11EdgeS001G032082P00AtanUp := by
  have hBridge1 : q11EdgeS001G032082P00AtanRatio = N3.frac (637354964050000000000) (10775799897624007530279) := rfl
  have hInt2 : 0 < (10775799897624007530279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65032684409 : Int)-1) * 10775799897624007530279 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7788670691950288810167 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (65032684409 : Int) * 10775799897624007530279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2987129205673718720111 rfl
  have hBridge5 : (rup q11EdgeS001G032082P00AtanRatio) = N3.frac (65032684409) 1099511627776 := root129_rup_cert (65032684409 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P00AtanUp = N3.frac (65032684409) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65032684409 : Int) * 1099511627776 = (65032684409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P00AtanRatio) = q11EdgeS001G032082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P00AtanH0 : Rat := ((8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G032082P00AtanH1 : Rat := ((146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G032082P00AtanH2 : Rat := ((4659170892589162749918537884600251587611333165164865359897549630477477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G032082P00AtanH3 : Rat := ((35228539924730409471296492627622108396023229439 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G032082P00AtanH4 : Rat := ((207189386959205096640215 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G032082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P00AtanP1 : Rat := ((66082031895476973601 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G032082P00AtanP2 : Rat := ((4366834939434836060453937511606050907201 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G032082P00AtanP3 : Rat := ((288569325750016094807048097480887356994189884570491977800801 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G032082P00AtanP4 : Rat := ((19069247388268848324243823451079142609027965153214510538195525535541155113654401 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G032082P00AtanP5 : Rat := ((1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G032082P00AtanP6 : Rat := ((83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G032082P00AtanH6_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 6 0 = q11EdgeS001G032082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P00AtanH5_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 5 1 = q11EdgeS001G032082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-66082031895476973601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH6)) = q11EdgeS001G032082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 5 0 q11EdgeS001G032082P00AtanH6 q11EdgeS001G032082P00AtanH5 q11EdgeS001G032082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71088646518c437f : q11EdgeS001G032082P00AtanH4 = N3.frac (207189386959205096640215) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanH4_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 4 2 = q11EdgeS001G032082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH4 = N3.frac (207189386959205096640215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_71088646518c437f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-66082031895476973601 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-66082031895476973601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH5) = N3.frac (-66082031895476973601) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-66082031895476973601 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207189386959205096640215 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH5)) = N3.frac (207189386959205096640215) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207189386959205096640215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207189386959205096640215 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH5)) = q11EdgeS001G032082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 4 1 q11EdgeS001G032082P00AtanH5 q11EdgeS001G032082P00AtanH4 q11EdgeS001G032082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5126c7bf36786728 : q11EdgeS001G032082P00AtanH3 = N3.frac (35228539924730409471296492627622108396023229439) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanH3_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 3 3 = q11EdgeS001G032082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH3 = N3.frac (35228539924730409471296492627622108396023229439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5126c7bf36786728
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH4 = N3.frac (207189386959205096640215) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_71088646518c437f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-66082031895476973601 : Int) * (207189386959205096640215 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-13691495677442512128012159464699461349964215 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH4) = N3.frac (-13691495677442512128012159464699461349964215) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-13691495677442512128012159464699461349964215 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35228539924730409471296492627622108396023229439 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH4)) = N3.frac (35228539924730409471296492627622108396023229439) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35228539924730409471296492627622108396023229439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35228539924730409471296492627622108396023229439 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH4)) = q11EdgeS001G032082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 3 2 q11EdgeS001G032082P00AtanH4 q11EdgeS001G032082P00AtanH3 q11EdgeS001G032082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d071843bc73ae454 : q11EdgeS001G032082P00AtanH2 = N3.frac (4659170892589162749918537884600251587611333165164865359897549630477477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanH2_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 2 4 = q11EdgeS001G032082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH2 = N3.frac (4659170892589162749918537884600251587611333165164865359897549630477477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d071843bc73ae454
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH3 = N3.frac (35228539924730409471296492627622108396023229439) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5126c7bf36786728
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-66082031895476973601 : Int) * (35228539924730409471296492627622108396023229439 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2327973498937118901504495845179885319260421208057764490730169039839 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH3) = N3.frac (-2327973498937118901504495845179885319260421208057764490730169039839) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2327973498937118901504495845179885319260421208057764490730169039839 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4659170892589162749918537884600251587611333165164865359897549630477477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH3)) = N3.frac (4659170892589162749918537884600251587611333165164865359897549630477477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4659170892589162749918537884600251587611333165164865359897549630477477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4659170892589162749918537884600251587611333165164865359897549630477477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH3)) = q11EdgeS001G032082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 2 3 q11EdgeS001G032082P00AtanH3 q11EdgeS001G032082P00AtanH2 q11EdgeS001G032082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5991ed3a90a6c74 : q11EdgeS001G032082P00AtanH1 = N3.frac (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanH1_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 1 5 = q11EdgeS001G032082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH1 = N3.frac (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c5991ed3a90a6c74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH2 = N3.frac (4659170892589162749918537884600251587611333165164865359897549630477477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d071843bc73ae454
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-66082031895476973601 : Int) * (4659170892589162749918537884600251587611333165164865359897549630477477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-307887479530554973489775366312323362209029209529144880214329942202948594431453976554084677 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH2) = N3.frac (-307887479530554973489775366312323362209029209529144880214329942202948594431453976554084677) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-307887479530554973489775366312323362209029209529144880214329942202948594431453976554084677 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH2)) = N3.frac (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH2)) = q11EdgeS001G032082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 1 4 q11EdgeS001G032082P00AtanH2 q11EdgeS001G032082P00AtanH1 q11EdgeS001G032082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_43bcb72faf76afac : q11EdgeS001G032082P00AtanH0 = N3.frac (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanH0_exact : hsum (-q11EdgeS001G032082P00AtanDown ^ 2) 0 6 = q11EdgeS001G032082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge8 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (-66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P00AtanH0 = N3.frac (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_43bcb72faf76afac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P00AtanH1 = N3.frac (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c5991ed3a90a6c74
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-66082031895476973601 : Int) * (146740647062115159379013647765739662638693845458230628212582058745566451482234414501059913403 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-9696920119521623423089275403541600938159677008028300229214484204156333394758850978073964845013681153897577074203 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH1) = N3.frac (-9696920119521623423089275403541600938159677008028300229214484204156333394758850978073964845013681153897577074203) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-9696920119521623423089275403541600938159677008028300229214484204156333394758850978073964845013681153897577074203 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH1)) = N3.frac (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P00AtanDown ^ 2)) * q11EdgeS001G032082P00AtanH1)) = q11EdgeS001G032082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P00AtanDown ^ 2) 0 5 q11EdgeS001G032082P00AtanH1 q11EdgeS001G032082P00AtanH0 q11EdgeS001G032082P00AtanH1_exact hBridge33
theorem q11EdgeS001G032082P00AtanP0_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4ebe275e4d4e13fd : q11EdgeS001G032082P00AtanP1 = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP1_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP1 = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4ebe275e4d4e13fd
  have hBridge2 : q11EdgeS001G032082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP0 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (66082031895476973601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (66082031895476973601 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP0 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 0 q11EdgeS001G032082P00AtanP0 q11EdgeS001G032082P00AtanP1 q11EdgeS001G032082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6db28530c9c9e461 : q11EdgeS001G032082P00AtanP2 = N3.frac (4366834939434836060453937511606050907201) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP2_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP2 = N3.frac (4366834939434836060453937511606050907201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6db28530c9c9e461
  have hBridge2 : q11EdgeS001G032082P00AtanP1 = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4ebe275e4d4e13fd
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (66082031895476973601 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4366834939434836060453937511606050907201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP1 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (4366834939434836060453937511606050907201) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4366834939434836060453937511606050907201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4366834939434836060453937511606050907201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP1 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 1 q11EdgeS001G032082P00AtanP1 q11EdgeS001G032082P00AtanP2 q11EdgeS001G032082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_be2145b2023f7406 : q11EdgeS001G032082P00AtanP3 = N3.frac (288569325750016094807048097480887356994189884570491977800801) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP3_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP3 = N3.frac (288569325750016094807048097480887356994189884570491977800801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_be2145b2023f7406
  have hBridge2 : q11EdgeS001G032082P00AtanP2 = N3.frac (4366834939434836060453937511606050907201) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6db28530c9c9e461
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4366834939434836060453937511606050907201 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (288569325750016094807048097480887356994189884570491977800801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP2 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (288569325750016094807048097480887356994189884570491977800801) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288569325750016094807048097480887356994189884570491977800801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (288569325750016094807048097480887356994189884570491977800801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP2 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 2 q11EdgeS001G032082P00AtanP2 q11EdgeS001G032082P00AtanP3 q11EdgeS001G032082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ac76457ae9df5924 : q11EdgeS001G032082P00AtanP4 = N3.frac (19069247388268848324243823451079142609027965153214510538195525535541155113654401) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP4_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP4 = N3.frac (19069247388268848324243823451079142609027965153214510538195525535541155113654401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac76457ae9df5924
  have hBridge2 : q11EdgeS001G032082P00AtanP3 = N3.frac (288569325750016094807048097480887356994189884570491977800801) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_be2145b2023f7406
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288569325750016094807048097480887356994189884570491977800801 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (19069247388268848324243823451079142609027965153214510538195525535541155113654401 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP3 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (19069247388268848324243823451079142609027965153214510538195525535541155113654401) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19069247388268848324243823451079142609027965153214510538195525535541155113654401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (19069247388268848324243823451079142609027965153214510538195525535541155113654401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP3 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 3 q11EdgeS001G032082P00AtanP3 q11EdgeS001G032082P00AtanP4 q11EdgeS001G032082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6527d42cad6efc26 : q11EdgeS001G032082P00AtanP5 = N3.frac (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP5_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP5 = N3.frac (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6527d42cad6efc26
  have hBridge2 : q11EdgeS001G032082P00AtanP4 = N3.frac (19069247388268848324243823451079142609027965153214510538195525535541155113654401) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac76457ae9df5924
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19069247388268848324243823451079142609027965153214510538195525535541155113654401 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP4 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP4 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 4 q11EdgeS001G032082P00AtanP4 q11EdgeS001G032082P00AtanP5 q11EdgeS001G032082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2e378c01cecba73 : q11EdgeS001G032082P00AtanP6 = N3.frac (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanP6_exact : (q11EdgeS001G032082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P00AtanP6 = N3.frac (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a2e378c01cecba73
  have hBridge2 : q11EdgeS001G032082P00AtanP5 = N3.frac (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6527d42cad6efc26
  have hBridge3 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8129085551 : Int) * (8129085551 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (66082031895476973601 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P00AtanDown ^ 2) = (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanDown) := pow_two q11EdgeS001G032082P00AtanDown
  have hBridge10 : (q11EdgeS001G032082P00AtanDown ^ 2) = N3.frac (66082031895476973601) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1260134614134323011392740080792298266132508974187890450810681576002773136162426995127379198914468001 : Int) * (66082031895476973601 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P00AtanP5 * (q11EdgeS001G032082P00AtanDown ^ 2)) = N3.frac (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P00AtanP5 * (q11EdgeS001G032082P00AtanDown ^ 2)) = q11EdgeS001G032082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P00AtanDown ^ 2) 5 q11EdgeS001G032082P00AtanP5 q11EdgeS001G032082P00AtanP6 q11EdgeS001G032082P00AtanP5_exact hBridge19
def q11EdgeS001G032082P00AtanSeries : QI := ⟨((16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Rat) / (45045 * 2 ^ 481)), ((16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G032082P00AtanShifted : QI := ⟨((16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Rat) / (45045 * 2 ^ 481)), ((16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G032082P00AtanPositive : QI := ⟨((8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Rat) / (859165191650390625 * 2 ^ 481)), ((8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G032082P00AtanValue : QI := ⟨((831075909381 : Rat) / 549755813888), ((415537954691 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_730e618913d585b0 : q11EdgeS001G032082P00AtanSeries.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec336f5d91678088 : q11EdgeS001G032082P00AtanSeries.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanSeries_exact : atser q11EdgeS001G032082P00AtanRatio = q11EdgeS001G032082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P00AtanRatio q11EdgeS001G032082P00AtanDown q11EdgeS001G032082P00AtanUp q11EdgeS001G032082P00AtanH0 q11EdgeS001G032082P00AtanP6 q11EdgeS001G032082P00AtanSeries
    q11EdgeS001G032082P00AtanDown_exact q11EdgeS001G032082P00AtanUp_exact q11EdgeS001G032082P00AtanH0_exact q11EdgeS001G032082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00AtanDown = N3.frac (8129085551) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G032082P00AtanUp = N3.frac (65032684409) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G032082P00AtanH0 = N3.frac (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_43bcb72faf76afac
  have hBridge7 : q11EdgeS001G032082P00AtanP6 = N3.frac (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_a2e378c01cecba73
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8129085551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8129085551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8129085551 : Int) * (8323307930375282482445250198900512466115142115726515932219567049347566441155890243782084273263887240195892827369957 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (67660882233337422835589094540462031974791978875263990532177377860327006333812839119270808858453801374369698792517654780191307 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) = N3.frac (67660882233337422835589094540462031974791978875263990532177377860327006333812839119270808858453801374369698792517654780191307) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8129085551 : Int) * (83272255763818901997735891934802690154514189765721187641820602671020805152905076481357937935190939329237620988436241601 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) = N3.frac (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat)) = N3.frac (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((67660882233337422835589094540462031974791978875263990532177377860327006333812839119270808858453801374369698792517654780191307 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) - ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat))) = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((67660882233337422835589094540462031974791978875263990532177377860327006333812839119270808858453801374369698792517654780191307 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (676927291128836704810479873841301982570991257448996181553683624507107233588867002899156734128115439327423176622711389683434207151 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16615013087925353716706397140605499979639735215382505932016671108745134021307223532975561346492122583353202672982080337130638086345663605455907893159 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) + ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat))) = N3.frac (16615013087925353716706397140605499979639735215382505932016671108745134021307223532975561346492122583353202672982080337130638086345663605455907893159) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65032684409 : Int) * 137438953472 - (8129085551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G032082P00AtanUp - q11EdgeS001G032082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16615013087925353716706397140605499979639735215382505932016671108745134021307223532975561346492122583353202672982080337130638086345663605455907893159 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) + ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P00AtanUp - q11EdgeS001G032082P00AtanDown)) = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P00AtanSeries.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_730e618913d585b0
  have hBridge52 : q11EdgeS001G032082P00AtanSeries.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec336f5d91678088
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) - ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat))) = q11EdgeS001G032082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanH0) + ((q11EdgeS001G032082P00AtanDown * q11EdgeS001G032082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P00AtanUp - q11EdgeS001G032082P00AtanDown)) = q11EdgeS001G032082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4dbbcd2d872229e8 : q11EdgeS001G032082P00AtanShifted.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_041b793349e93a0b : q11EdgeS001G032082P00AtanShifted.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanShifted_exact : atanS q11EdgeS001G032082P00AtanReduced = q11EdgeS001G032082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P00AtanReduced q11EdgeS001G032082P00AtanRatio q11EdgeS001G032082P00AtanIndex q11EdgeS001G032082P00AtanSeries q11EdgeS001G032082P00AtanShifted
    q11EdgeS001G032082P00AtanIndex_exact q11EdgeS001G032082P00AtanRatio_exact q11EdgeS001G032082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00AtanSeries.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_730e618913d585b0
  have hBridge5 : q11EdgeS001G032082P00AtanSeries.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ec336f5d91678088
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P00AtanSeries.lo) = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P00AtanSeries.hi) = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P00AtanShifted.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4dbbcd2d872229e8
  have hBridge17 : q11EdgeS001G032082P00AtanShifted.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_041b793349e93a0b
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P00AtanSeries.lo) = q11EdgeS001G032082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P00AtanSeries.hi) = q11EdgeS001G032082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9e4a6f8d172cb4aa : q11EdgeS001G032082P00AtanPositive.lo = N3.frac (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bbe625292ef82c99 : q11EdgeS001G032082P00AtanPositive.hi = N3.frac (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G032082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P00AtanPositive_exact : atanP q11EdgeS001G032082P00AtanMagnitude = q11EdgeS001G032082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P00AtanMagnitude q11EdgeS001G032082P00AtanReduced q11EdgeS001G032082P00AtanShifted q11EdgeS001G032082P00AtanPositive
    q11EdgeS001G032082P00AtanReduced_exact q11EdgeS001G032082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00AtanMagnitude = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (10775799897624007530279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10138444933574007530278 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P00AtanShifted.lo = N3.frac (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4dbbcd2d872229e8
  have hBridge24 : q11EdgeS001G032082P00AtanShifted.hi = N3.frac (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_041b793349e93a0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (16615013088181138484955581612361705377501572436085316674924172999568413130854816476202655170368905988661026734003053366706843242478601622099352792999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P00AtanShifted.hi) = N3.frac (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (16615013087925349025600269617767135643014209495159766715047256987201595854279705698722432575643792492197035165142085798088024090955733099256852336729 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P00AtanShifted.lo) = N3.frac (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P00AtanPositive.lo = N3.frac (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e4a6f8d172cb4aa
  have hBridge46 : q11EdgeS001G032082P00AtanPositive.hi = N3.frac (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bbe625292ef82c99
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P00AtanShifted.hi) = q11EdgeS001G032082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P00AtanShifted.lo) = q11EdgeS001G032082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P00AtanValue_exact : atanI q11EdgeS001G032082P00AtanArgument = q11EdgeS001G032082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P00AtanArgument q11EdgeS001G032082P00AtanMagnitude q11EdgeS001G032082P00AtanPositive q11EdgeS001G032082P00AtanValue
    q11EdgeS001G032082P00AtanMagnitude_exact q11EdgeS001G032082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00AtanArgument = N3.frac (10775799897624007530279) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (10775799897624007530279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775799897624007530279 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P00AtanPositive.lo = N3.frac (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e4a6f8d172cb4aa
  have hBridge10 : q11EdgeS001G032082P00AtanPositive.hi = N3.frac (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bbe625292ef82c99
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1662151818762 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1894140691398760256848802328784085695686178987525120939131993548890081558723972480334806768576697209321398641073282932540999507574811467620907577393967892858404864 rfl
  have hInt13 : (8109152178899554439912364407292337665433834762732620841052818958019213727613438332097238228126534542093710329051156371882035990881729953501192075878872482623950389 : Int) * 1099511627776 < ((1662151818762 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3470054691634376876275894296583390815027230563574413114306220762569454802021890188973633951504441242861157668144695023404032767223526118271649222606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P00AtanPositive.lo) = N3.frac (1662151818762) 1099511627776 := root129_rdn_cert (1662151818762 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1662151818764 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1894239100514711711140358888561856826571599693303256770166705777925984305298216932565691306803467485102071468268581326446023596660467314625662683411404597911093247 rfl
  have hInt17 : (8109152178904433236695077412912996700832569874218786492799595005644378780627804825893462274728335020457647391371596998541958842303973188824635583968219089987006923 : Int) * 1099511627776 ≤ (1662151818764 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3469956282518425421984337736805619684141809857796277283271508533533552055447645736742749413277670967080484840949396629499008678137870271266894116588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G032082P00AtanPositive.hi) = N3.frac (1662151818764) 1099511627776 := root129_rup_cert (1662151818764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P00AtanValue.lo = N3.frac (831075909381) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G032082P00AtanValue.hi = N3.frac (415537954691) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662151818762 : Int) * 549755813888 = (831075909381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P00AtanPositive.lo) = q11EdgeS001G032082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662151818764 : Int) * 274877906944 = (415537954691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P00AtanPositive.hi) = q11EdgeS001G032082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P00 : EV := ⟨⟨((-85083811187 : Rat) / 274877906944), ((-340335244745 : Rat) / 1099511627776)⟩, ⟨((1685589522597 : Rat) / 2199023255552), ((1685589522599 : Rat) / 2199023255552)⟩, ⟨((831075909381 : Rat) / 549755813888), ((415537954691 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G032082P00AtU_exact : edge q11EdgeS001G032082P00U q11EdgeS001G032082Y = q11EdgeS001G032082P00 := by
  refine q11Edge082_exact q11EdgeS001G032082P00U q11EdgeS001G032082Y q11EdgeS001G032082P00LogArgument q11EdgeS001G032082P00AtanArgument q11EdgeS001G032082P00LogValue q11EdgeS001G032082P00AtanValue q11EdgeS001G032082P00
    q11EdgeS001G032082P00LogArgument_exact q11EdgeS001G032082P00AtanArgument_exact q11EdgeS001G032082P00LogValue_exact q11EdgeS001G032082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P00U = N3.frac (10775799897624007530279) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (10775799897624007530279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10775799897624007530279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P00LogValue.lo = N3.frac (1685589522597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P00LogValue.hi = N3.frac (1685589522599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1685589522597 : Int) * (2199023255552 : Int) = (1685589522597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) = N3.frac (1685589522597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1685589522599 : Int) * (2199023255552 : Int) = (1685589522599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) = N3.frac (1685589522599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P00AtanValue.lo = N3.frac (831075909381) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G032082P00AtanValue.hi = N3.frac (415537954691) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1685589522597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513433732955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) - (1 : Rat)) = N3.frac (-513433732955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10775799897624007530279 : Int) * (-513433732955 : Int) * (2205836933368896877127891156992000 : Int) = (-1106531833402640204259635432528889 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1106531833402640204259635432528889) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (831075909381 : Int) * (4308275260486126713140412416 : Int) = (827641181791169238676640625 : Int) * 1003098501937027721 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.lo) = N3.frac (827641181791169238676640625) (4308275260486126713140412416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4308275260486126713140412416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2205836933368896877127891156992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1106531833402640204259635432528889 : Int) * 4308275260486126713140412416 + (827641181791169238676640625 : Int) * 2205836933368896877127891156992000) * (2205836933368896877127891156992000 : Int) = (-682779548325561554057195432528889 : Int) * 2205836933368896877127891156992000 * 4308275260486126713140412416 := rfl
  have hBridge57 : ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.lo)) = N3.frac (-682779548325561554057195432528889) (2205836933368896877127891156992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1685589522599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513433732953 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) - (1 : Rat)) = N3.frac (-513433732953) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10775799897624007530279 : Int) * (-513433732953 : Int) * (11029184666844484385639455784960000 : Int) = (-5532659166991649421502929147583887 : Int) * 5015492509685138605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5532659166991649421502929147583887) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (415537954691 : Int) * (2154137630243063356570206208 : Int) = (413820590896082552903984375 : Int) * 1003098501937027721 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.hi) = N3.frac (413820590896082552903984375) (2154137630243063356570206208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2154137630243063356570206208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11029184666844484385639455784960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5532659166991649421502929147583887 : Int) * 2154137630243063356570206208 + (413820590896082552903984375 : Int) * 11029184666844484385639455784960000) * (11029184666844484385639455784960000 : Int) = (-3413897741603706750634529147583887 : Int) * 11029184666844484385639455784960000 * 2154137630243063356570206208 := rfl
  have hBridge77 : ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.hi)) = N3.frac (-3413897741603706750634529147583887) (11029184666844484385639455784960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2205836933368896877127891156992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-340335244748 : Int) * 2205836933368896877127891156992000 ≤ (-682779548325561554057195432528889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681047357382553186786086943195136 rfl
  have hInt80 : (-682779548325561554057195432528889 : Int) * 1099511627776 < ((-340335244748 : Int)+1) * 2205836933368896877127891156992000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1524789575986343690341804213796863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.lo))) = N3.frac (-340335244748) 1099511627776 := root129_rdn_cert (-340335244748 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11029184666844484385639455784960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-340335244745 : Int)-1) * 11029184666844484385639455784960000 < (-3413897741603706750634529147583887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7846218801248768357329812940914687 rfl
  have hInt84 : (-3413897741603706750634529147583887 : Int) * 1099511627776 ≤ (-340335244745 : Int) * 11029184666844484385639455784960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3182965865595716028309642844045312 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.hi))) = N3.frac (-340335244745) 1099511627776 := root129_rup_cert (-340335244745 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P00.g.lo = N3.frac (-85083811187) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-340335244748 : Int) * 274877906944 = (-85083811187 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.lo))) = q11EdgeS001G032082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P00.g.hi = N3.frac (-340335244745) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-340335244745 : Int) * 1099511627776 = (-340335244745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P00AtanValue.hi))) = q11EdgeS001G032082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P00.l.lo = N3.frac (1685589522597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1685589522597 : Int) * 2199023255552 = (1685589522597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.lo) = q11EdgeS001G032082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P00.l.hi = N3.frac (1685589522599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1685589522599 : Int) * 2199023255552 = (1685589522599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P00LogValue.hi) = q11EdgeS001G032082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P00.a.lo = N3.frac (831075909381) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831075909381 : Int) * 549755813888 = (831075909381 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G032082P00AtanValue.lo = q11EdgeS001G032082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P00.a.hi = N3.frac (415537954691) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (415537954691 : Int) * 274877906944 = (415537954691 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G032082P00AtanValue.hi = q11EdgeS001G032082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P00_exact : edge (q11EdgeS001G032082X - pinnedEdge 0) q11EdgeS001G032082Y = q11EdgeS001G032082P00 := by
  rw [q11EdgeS001G032082P00U_exact]
  exact q11EdgeS001G032082P00AtU_exact

end Li2Lean.P0.Q11Data
end
