/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P00U : Rat := ((10769581569704684065839 : Rat) / 5031030560458060805000)
def q11EdgeS002G022082P00LogArgument : Rat := ((116797523997013390153854433475429384086773921 : Rat) / 25311268500262949416796221301077248025000000)
def q11EdgeS002G022082P00AtanArgument : Rat := ((1196620174411631562871 : Rat) / 100224243050000000000)
theorem q11EdgeS002G022082P00U_exact : q11EdgeS002G022082X - pinnedEdge 0 = q11EdgeS002G022082P00U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (8 : Int) * 5031030560458060805000) * (5031030560458060805000 : Int) = (10769581569704684065839 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 0) = N3.frac (10769581569704684065839) (5031030560458060805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P00U = N3.frac (10769581569704684065839) (5031030560458060805000) := rfl
  have hInt9 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10769581569704684065839 : Int) * 5031030560458060805000 = (10769581569704684065839 : Int) * 5031030560458060805000 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 0) = q11EdgeS002G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P00LogArgument_exact : q11EdgeS002G022082P00U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P00LogArgument := by
  have hBridge1 : q11EdgeS002G022082P00U = N3.frac (10769581569704684065839) (5031030560458060805000) := rfl
  have hInt2 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10769581569704684065839 : Int) * (10769581569704684065839 : Int) * (25311268500262949416796221301077248025000000 : Int) = (115983887186522806816351933475429384086773921 : Int) * 5031030560458060805000 * 5031030560458060805000 := rfl
  have hBridge6 : (q11EdgeS002G022082P00U * q11EdgeS002G022082P00U) = N3.frac (115983887186522806816351933475429384086773921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00U ^ 2) = (q11EdgeS002G022082P00U * q11EdgeS002G022082P00U) := pow_two q11EdgeS002G022082P00U
  have hBridge8 : (q11EdgeS002G022082P00U ^ 2) = N3.frac (115983887186522806816351933475429384086773921) (25311268500262949416796221301077248025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115983887186522806816351933475429384086773921 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 25311268500262949416796221301077248025000000) * (25311268500262949416796221301077248025000000 : Int) = (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P00U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P00LogArgument = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := rfl
  have hInt23 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 = (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 := rfl
  have hBridge26 : ((q11EdgeS002G022082P00U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P00AtanArgument_exact : q11EdgeS002G022082P00U / q11EdgeS002G022082Y = q11EdgeS002G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P00U = N3.frac (10769581569704684065839) (5031030560458060805000) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10769581569704684065839 : Int) * 1006206112091612161 * (100224243050000000000 : Int) = (1196620174411631562871 : Int) * 5031030560458060805000 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P00U / q11EdgeS002G022082Y) = N3.frac (1196620174411631562871) (100224243050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P00AtanArgument = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hInt10 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1196620174411631562871 : Int) * 100224243050000000000 = (1196620174411631562871 : Int) * 100224243050000000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P00U / q11EdgeS002G022082Y) = q11EdgeS002G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P00LogK : Int := 2
def q11EdgeS002G022082P00LogDown : Rat := ((1268409717679 : Rat) / 1099511627776)
def q11EdgeS002G022082P00LogUp : Rat := ((79275607355 : Rat) / 68719476736)
def q11EdgeS002G022082P00LogY : Rat := ((168898089903 : Rat) / 2367921345455)
theorem q11EdgeS002G022082P00LogK_exact : logRed q11EdgeS002G022082P00LogArgument = q11EdgeS002G022082P00LogK := by
  have hBridge1 : q11EdgeS002G022082P00LogArgument = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := rfl
  have hInt2 : (25311268500262949416796221301077248025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2932056325895936427213290396845865885135519 : Int) * 116797523997013390153854433475429384086773921 + (13529820486115418895791916699568930588957144 : Int) * 25311268500262949416796221301077248025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P00LogArgument.num = (116797523997013390153854433475429384086773921 : Int) ∧ q11EdgeS002G022082P00LogArgument.den = (25311268500262949416796221301077248025000000 : Nat) := N3.canonical hInt2 (-2932056325895936427213290396845865885135519) (13529820486115418895791916699568930588957144) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116797523997013390153854433475429384086773921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116797523997013390153854433475429384086773921 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116797523997013390153854433475429384086773921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25311268500262949416796221301077248025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25311268500262949416796221301077248025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25311268500262949416796221301077248025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116797523997013390153854433475429384086773921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P00LogArgument / pow2z (2 : Int)) = N3.frac (116797523997013390153854433475429384086773921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101245074001051797667184885204308992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101245074001051797667184885204308992099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116797523997013390153854433475429384086773921 : Int) * 3 ≤ (4 : Int) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54587724013167020207176240390947816139678237 rfl
  have hBridge42 : (q11EdgeS002G022082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101245074001051797667184885204308992100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101245074001051797667184885204308992099999999 rfl
  have hInt45 : (2 : Int) * 101245074001051797667184885204308992100000000 ≤ (116797523997013390153854433475429384086773921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147902423988936575127193530017670168060321763 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G022082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116797523997013390153854433475429384086773921 : Int) - (Nat.log2 25311268500262949416796221301077248025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G022082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G022082P00LogDown_exact : rdn (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK) = q11EdgeS002G022082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogArgument = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116797523997013390153854433475429384086773921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK) = N3.frac (116797523997013390153854433475429384086773921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1268409717679 : Int) * 101245074001051797667184885204308992100000000 ≤ (116797523997013390153854433475429384086773921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99040742443248186430074093947863775316029696 rfl
  have hInt18 : (116797523997013390153854433475429384086773921 : Int) * 1099511627776 < ((1268409717679 : Int)+1) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2204331557803611237110791256445216783970303 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK)) = N3.frac (1268409717679) 1099511627776 := root129_rdn_cert (1268409717679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P00LogDown = N3.frac (1268409717679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268409717679 : Int) * 1099511627776 = (1268409717679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK)) = q11EdgeS002G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P00LogUp_exact : rup (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK) = q11EdgeS002G022082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogArgument = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := rfl
  have hInt10 : (25311268500262949416796221301077248025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101245074001051797667184885204308992100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116797523997013390153854433475429384086773921 : Int) * 1 * (101245074001051797667184885204308992100000000 : Int) = (116797523997013390153854433475429384086773921 : Int) * 25311268500262949416796221301077248025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK) = N3.frac (116797523997013390153854433475429384086773921) (101245074001051797667184885204308992100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101245074001051797667184885204308992100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1268409717680 : Int)-1) * 101245074001051797667184885204308992100000000 < (116797523997013390153854433475429384086773921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99040742443248186430074093947863775316029695 rfl
  have hInt18 : (116797523997013390153854433475429384086773921 : Int) * 1099511627776 ≤ (1268409717680 : Int) * 101245074001051797667184885204308992100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2204331557803611237110791256445216783970304 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK)) = N3.frac (1268409717680) 1099511627776 := root129_rup_cert (1268409717680 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P00LogUp = N3.frac (79275607355) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1268409717680 : Int) * 68719476736 = (79275607355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P00LogArgument / pow2z q11EdgeS002G022082P00LogK)) = q11EdgeS002G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P00LogY_exact : logCoordinate q11EdgeS002G022082P00LogDown = q11EdgeS002G022082P00LogY := by
  have hBridge1 : q11EdgeS002G022082P00LogDown = N3.frac (1268409717679) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1268409717679 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (168898089903 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P00LogDown - (1 : Rat)) = N3.frac (168898089903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1268409717679 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2367921345455 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P00LogDown + (1 : Rat)) = N3.frac (2367921345455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168898089903 : Int) * 1099511627776 * (2367921345455 : Int) = (168898089903 : Int) * 1099511627776 * (2367921345455 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P00LogDown - (1 : Rat)) / (q11EdgeS002G022082P00LogDown + (1 : Rat))) = N3.frac (168898089903) (2367921345455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P00LogDown = ((q11EdgeS002G022082P00LogDown - (1 : Rat)) / (q11EdgeS002G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P00LogDown = N3.frac (168898089903) (2367921345455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt23 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168898089903 : Int) * 2367921345455 = (168898089903 : Int) * 2367921345455 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P00LogDown = q11EdgeS002G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P00LogH0 : Rat := ((427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668 : Rat) / 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125)
def q11EdgeS002G022082P00LogH1 : Rat := ((76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581 : Rat) / 228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375)
def q11EdgeS002G022082P00LogH2 : Rat := ((2724620227883203373679909559816596784536650708989768101929288723002530735328 : Rat) / 13573578531128470092945318500544422610454251797141141777071776818481018078125)
def q11EdgeS002G022082P00LogH3 : Rat := ((347203448307412855674015896944733897234231521547767 : Rat) / 2420805040819981677697744432344641262817999227498125)
def q11EdgeS002G022082P00LogH4 : Rat := ((61934305563831528775671956 : Rat) / 555098098327880327466545475)
def q11EdgeS002G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P00LogP1 : Rat := ((28526564772881870549409 : Rat) / 5607051498261417449157025)
def q11EdgeS002G022082P00LogP2 : Rat := ((813764897741424886681247825305410931510249281 : Rat) / 31439026504155606203866810809670665750883106850625)
def q11EdgeS002G022082P00LogP3 : Rat := ((23213917065318348834946365274395043206163751087704386935550017224929 : Rat) / 176280240664006105103185954552524968966938335027807036065867231408844390625)
def q11EdgeS002G022082P00LogP4 : Rat := ((662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961 : Rat) / 988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625)
def q11EdgeS002G022082P00LogP5 : Rat := ((18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049 : Rat) / 5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625)
def q11EdgeS002G022082P00LogP6 : Rat := ((538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041 : Rat) / 31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625)
theorem q11EdgeS002G022082P00LogH6_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 6 0 = q11EdgeS002G022082P00LogH6 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P00LogH5_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 5 1 = q11EdgeS002G022082P00LogH5 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5607051498261417449157025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH6)) = q11EdgeS002G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 5 0 q11EdgeS002G022082P00LogH6 q11EdgeS002G022082P00LogH5 q11EdgeS002G022082P00LogH6_exact hBridge32
theorem q11EdgeS002G022082P00LogH4_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 4 2 = q11EdgeS002G022082P00LogH4 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH4 = N3.frac (61934305563831528775671956) (555098098327880327466545475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61677566480875591940727275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (1 : Int) * (61677566480875591940727275 : Int) = (28526564772881870549409 : Int) * 5607051498261417449157025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH5) = N3.frac (28526564772881870549409) (61677566480875591940727275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61677566480875591940727275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555098098327880327466545475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61677566480875591940727275 + (28526564772881870549409 : Int) * 9) * (555098098327880327466545475 : Int) = (61934305563831528775671956 : Int) * 9 * 61677566480875591940727275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH5)) = N3.frac (61934305563831528775671956) (555098098327880327466545475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555098098327880327466545475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555098098327880327466545475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61934305563831528775671956 : Int) * 555098098327880327466545475 = (61934305563831528775671956 : Int) * 555098098327880327466545475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH5)) = q11EdgeS002G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 4 1 q11EdgeS002G022082P00LogH5 q11EdgeS002G022082P00LogH4 q11EdgeS002G022082P00LogH5_exact hBridge32
theorem q11EdgeS002G022082P00LogH3_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 3 3 = q11EdgeS002G022082P00LogH3 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH3 = N3.frac (347203448307412855674015896944733897234231521547767) (2420805040819981677697744432344641262817999227498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH4 = N3.frac (61934305563831528775671956) (555098098327880327466545475) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (555098098327880327466545475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (345829291545711668242534918906377323259714175356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (61934305563831528775671956 : Int) * (345829291545711668242534918906377323259714175356875 : Int) = (196308108814455347354425434050939139216763741556 : Int) * 5607051498261417449157025 * 555098098327880327466545475 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH4) = N3.frac (196308108814455347354425434050939139216763741556) (345829291545711668242534918906377323259714175356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (345829291545711668242534918906377323259714175356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2420805040819981677697744432344641262817999227498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 345829291545711668242534918906377323259714175356875 + (196308108814455347354425434050939139216763741556 : Int) * 7) * (2420805040819981677697744432344641262817999227498125 : Int) = (347203448307412855674015896944733897234231521547767 : Int) * 7 * 345829291545711668242534918906377323259714175356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH4)) = N3.frac (347203448307412855674015896944733897234231521547767) (2420805040819981677697744432344641262817999227498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2420805040819981677697744432344641262817999227498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2420805040819981677697744432344641262817999227498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347203448307412855674015896944733897234231521547767 : Int) * 2420805040819981677697744432344641262817999227498125 = (347203448307412855674015896944733897234231521547767 : Int) * 2420805040819981677697744432344641262817999227498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH4)) = q11EdgeS002G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 3 2 q11EdgeS002G022082P00LogH4 q11EdgeS002G022082P00LogH3 q11EdgeS002G022082P00LogH4_exact hBridge32
theorem q11EdgeS002G022082P00LogH2_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 2 4 = q11EdgeS002G022082P00LogH2 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH2 = N3.frac (2724620227883203373679909559816596784536650708989768101929288723002530735328) (13573578531128470092945318500544422610454251797141141777071776818481018078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH3 = N3.frac (347203448307412855674015896944733897234231521547767) (2420805040819981677697744432344641262817999227498125) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2420805040819981677697744432344641262817999227498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (347203448307412855674015896944733897234231521547767 : Int) * (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) = (9904521657509355090845859707712262445800349561539746514933359306327119703 : Int) * 5607051498261417449157025 * 2420805040819981677697744432344641262817999227498125 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH3) = N3.frac (9904521657509355090845859707712262445800349561539746514933359306327119703) (13573578531128470092945318500544422610454251797141141777071776818481018078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13573578531128470092945318500544422610454251797141141777071776818481018078125 + (9904521657509355090845859707712262445800349561539746514933359306327119703 : Int) * 5) * (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) = (2724620227883203373679909559816596784536650708989768101929288723002530735328 : Int) * 5 * 13573578531128470092945318500544422610454251797141141777071776818481018078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH3)) = N3.frac (2724620227883203373679909559816596784536650708989768101929288723002530735328) (13573578531128470092945318500544422610454251797141141777071776818481018078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2724620227883203373679909559816596784536650708989768101929288723002530735328 : Int) * 13573578531128470092945318500544422610454251797141141777071776818481018078125 = (2724620227883203373679909559816596784536650708989768101929288723002530735328 : Int) * 13573578531128470092945318500544422610454251797141141777071776818481018078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH3)) = q11EdgeS002G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 2 3 q11EdgeS002G022082P00LogH3 q11EdgeS002G022082P00LogH2 q11EdgeS002G022082P00LogH3_exact hBridge32
theorem q11EdgeS002G022082P00LogH1_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 1 5 = q11EdgeS002G022082P00LogH1 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH1 = N3.frac (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581) (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH2 = N3.frac (2724620227883203373679909559816596784536650708989768101929288723002530735328) (13573578531128470092945318500544422610454251797141141777071776818481018078125) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13573578531128470092945318500544422610454251797141141777071776818481018078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (2724620227883203373679909559816596784536650708989768101929288723002530735328 : Int) * (76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125 : Int) = (77724055412214363827423095393440140788312588013592301401178889092028744300277810460877112125821152 : Int) * 5607051498261417449157025 * 13573578531128470092945318500544422610454251797141141777071776818481018078125 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH2) = N3.frac (77724055412214363827423095393440140788312588013592301401178889092028744300277810460877112125821152) (76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125 + (77724055412214363827423095393440140788312588013592301401178889092028744300277810460877112125821152 : Int) * 3) * (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 : Int) = (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581 : Int) * 3 * 76107753839732898140637410242385724688742149707180290314979569928341184872845201837078302066842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH2)) = N3.frac (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581) (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581 : Int) * 228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 = (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581 : Int) * 228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH2)) = q11EdgeS002G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 1 4 q11EdgeS002G022082P00LogH2 q11EdgeS002G022082P00LogH1 q11EdgeS002G022082P00LogH2_exact hBridge32
theorem q11EdgeS002G022082P00LogH0_exact : hsum (q11EdgeS002G022082P00LogY ^ 2) 0 6 = q11EdgeS002G022082P00LogH0 := by
  have hBridge1 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt2 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge6 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge8 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P00LogH0 = N3.frac (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668) (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P00LogH1 = N3.frac (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581) (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375) := rfl
  have hInt19 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28526564772881870549409 : Int) * (76340926005969541232119679528566045111107087471221067219183106595617271105746035268460933403220041581 : Int) * (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) = (725914790177024063658820966755870256908455938562710581878490784750910940519198916976486927512518681226360134243585431658543 : Int) * 5607051498261417449157025 * 228323261519198694421912230727157174066226449121540870944938709785023554618535605511234906200527734375 := rfl
  have hBridge23 : ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH1) = N3.frac (725914790177024063658820966755870256908455938562710581878490784750910940519198916976486927512518681226360134243585431658543) (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 + (725914790177024063658820966755870256908455938562710581878490784750910940519198916976486927512518681226360134243585431658543 : Int) * 1) * (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) = (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668 : Int) * 1 * 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH1)) = N3.frac (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668) (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668 : Int) * 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 = (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668 : Int) * 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P00LogY ^ 2) * q11EdgeS002G022082P00LogH1)) = q11EdgeS002G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 0 5 q11EdgeS002G022082P00LogH1 q11EdgeS002G022082P00LogH0 q11EdgeS002G022082P00LogH1_exact hBridge32
theorem q11EdgeS002G022082P00LogP0_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P00LogP0 := by
  have hBridge1 : q11EdgeS002G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P00LogP1_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P00LogP1 := by
  have hBridge1 : q11EdgeS002G022082P00LogP1 = N3.frac (28526564772881870549409) (5607051498261417449157025) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28526564772881870549409 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 1 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP0 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28526564772881870549409 : Int) * 5607051498261417449157025 = (28526564772881870549409 : Int) * 5607051498261417449157025 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP0 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 0 q11EdgeS002G022082P00LogP0 q11EdgeS002G022082P00LogP1 q11EdgeS002G022082P00LogP0_exact hBridge19
theorem q11EdgeS002G022082P00LogP2_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P00LogP2 := by
  have hBridge1 : q11EdgeS002G022082P00LogP2 = N3.frac (813764897741424886681247825305410931510249281) (31439026504155606203866810809670665750883106850625) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP1 = N3.frac (28526564772881870549409) (5607051498261417449157025) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31439026504155606203866810809670665750883106850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28526564772881870549409 : Int) * (28526564772881870549409 : Int) * (31439026504155606203866810809670665750883106850625 : Int) = (813764897741424886681247825305410931510249281 : Int) * 5607051498261417449157025 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP1 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (813764897741424886681247825305410931510249281) (31439026504155606203866810809670665750883106850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31439026504155606203866810809670665750883106850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31439026504155606203866810809670665750883106850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (813764897741424886681247825305410931510249281 : Int) * 31439026504155606203866810809670665750883106850625 = (813764897741424886681247825305410931510249281 : Int) * 31439026504155606203866810809670665750883106850625 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP1 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 1 q11EdgeS002G022082P00LogP1 q11EdgeS002G022082P00LogP2 q11EdgeS002G022082P00LogP1_exact hBridge19
theorem q11EdgeS002G022082P00LogP3_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P00LogP3 := by
  have hBridge1 : q11EdgeS002G022082P00LogP3 = N3.frac (23213917065318348834946365274395043206163751087704386935550017224929) (176280240664006105103185954552524968966938335027807036065867231408844390625) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP2 = N3.frac (813764897741424886681247825305410931510249281) (31439026504155606203866810809670665750883106850625) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (31439026504155606203866810809670665750883106850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176280240664006105103185954552524968966938335027807036065867231408844390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (813764897741424886681247825305410931510249281 : Int) * (28526564772881870549409 : Int) * (176280240664006105103185954552524968966938335027807036065867231408844390625 : Int) = (23213917065318348834946365274395043206163751087704386935550017224929 : Int) * 31439026504155606203866810809670665750883106850625 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP2 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (23213917065318348834946365274395043206163751087704386935550017224929) (176280240664006105103185954552524968966938335027807036065867231408844390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176280240664006105103185954552524968966938335027807036065867231408844390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176280240664006105103185954552524968966938335027807036065867231408844390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23213917065318348834946365274395043206163751087704386935550017224929 : Int) * 176280240664006105103185954552524968966938335027807036065867231408844390625 = (23213917065318348834946365274395043206163751087704386935550017224929 : Int) * 176280240664006105103185954552524968966938335027807036065867231408844390625 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP2 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 2 q11EdgeS002G022082P00LogP2 q11EdgeS002G022082P00LogP3 q11EdgeS002G022082P00LogP2_exact hBridge19
theorem q11EdgeS002G022082P00LogP4_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P00LogP4 := by
  have hBridge1 : q11EdgeS002G022082P00LogP4 = N3.frac (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961) (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP3 = N3.frac (23213917065318348834946365274395043206163751087704386935550017224929) (176280240664006105103185954552524968966938335027807036065867231408844390625) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (176280240664006105103185954552524968966938335027807036065867231408844390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23213917065318348834946365274395043206163751087704386935550017224929 : Int) * (28526564772881870549409 : Int) * (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 : Int) = (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961 : Int) * 176280240664006105103185954552524968966938335027807036065867231408844390625 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP3 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961) (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961 : Int) * 988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 = (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961 : Int) * 988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP3 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 3 q11EdgeS002G022082P00LogP3 q11EdgeS002G022082P00LogP4 q11EdgeS002G022082P00LogP3_exact hBridge19
theorem q11EdgeS002G022082P00LogP5_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P00LogP5 := by
  have hBridge1 : q11EdgeS002G022082P00LogP5 = N3.frac (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049) (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP4 = N3.frac (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961) (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (662213308796111702636515479372564619339947150834210566732452344864085827164935550761016961 : Int) * (28526564772881870549409 : Int) * (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 : Int) = (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049 : Int) * 988412387528998677151135197953061359594053892301042731363371038030404998348638984897120806062890625 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP4 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049) (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049 : Int) * 5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 = (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049 : Int) * 5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP4 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 4 q11EdgeS002G022082P00LogP4 q11EdgeS002G022082P00LogP5 q11EdgeS002G022082P00LogP4_exact hBridge19
theorem q11EdgeS002G022082P00LogP6_exact : (q11EdgeS002G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P00LogP6 := by
  have hBridge1 : q11EdgeS002G022082P00LogP6 = N3.frac (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041) (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625) := rfl
  have hBridge2 : q11EdgeS002G022082P00LogP5 = N3.frac (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049) (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625) := rfl
  have hBridge3 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hInt4 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge8 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge10 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge9.trans hBridge8
  have hInt11 : (5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18890670846836704241461740794269092872976142852787635706227319675325766892462932823824116161566791927456637526049 : Int) * (28526564772881870549409 : Int) * (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 : Int) = (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041 : Int) * 5542079158394616796223326686940204598180412875543421017937116804429773299232147542880475352441348246285661245325541025390625 * 5607051498261417449157025 := rfl
  have hBridge15 : (q11EdgeS002G022082P00LogP5 * (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041) (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041 : Int) * 31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 = (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041 : Int) * 31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 := rfl
  have hBridge19 : (q11EdgeS002G022082P00LogP5 * (q11EdgeS002G022082P00LogY ^ 2)) = q11EdgeS002G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00LogY ^ 2) 5 q11EdgeS002G022082P00LogP5 q11EdgeS002G022082P00LogP6 q11EdgeS002G022082P00LogP5_exact hBridge19
def q11EdgeS002G022082P00LogPositive : QI := ⟨((420341145663 : Rat) / 274877906944), ((840682291327 : Rat) / 549755813888)⟩
theorem q11EdgeS002G022082P00LogPositive_exact : logPos q11EdgeS002G022082P00LogArgument q11EdgeS002G022082P00LogK = q11EdgeS002G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P00LogArgument q11EdgeS002G022082P00LogK q11EdgeS002G022082P00LogDown q11EdgeS002G022082P00LogUp q11EdgeS002G022082P00LogY q11EdgeS002G022082P00LogH0 q11EdgeS002G022082P00LogP6 q11EdgeS002G022082P00LogPositive
    q11EdgeS002G022082P00LogDown_exact q11EdgeS002G022082P00LogUp_exact q11EdgeS002G022082P00LogY_exact q11EdgeS002G022082P00LogH0_exact q11EdgeS002G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00LogDown = N3.frac (1268409717679) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P00LogUp = N3.frac (79275607355) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G022082P00LogY = N3.frac (168898089903) (2367921345455) := rfl
  have hBridge7 : q11EdgeS002G022082P00LogH0 = N3.frac (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668) (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125) := rfl
  have hBridge8 : q11EdgeS002G022082P00LogP6 = N3.frac (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041) (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1268409717679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268409717678 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2367921345455 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367921345454 rfl
  have hInt15 : (0 : Int) * 2367921345455 ≤ (168898089903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168898089903 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G022082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168898089903 : Int) * (427466009986562517372854975861151624316800247355406128963036484725843454981394559718773089065496333645222276024310244386736668 : Int) * (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) = (72198192585187131881170459084777681888973409131126022362676148361094594166951711539696439593841226015327635682372233069994950852650663204 : Int) * 2367921345455 * 426740095196385493309196154894395754059891791416843418381157993941092544040875360801796602137983814963995915890066658955078125 := rfl
  have hBridge21 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0) = N3.frac (72198192585187131881170459084777681888973409131126022362676148361094594166951711539696439593841226015327635682372233069994950852650663204) (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (72198192585187131881170459084777681888973409131126022362676148361094594166951711539696439593841226015327635682372233069994950852650663204 : Int) * (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) = (144396385170374263762340918169555363777946818262252044725352296722189188333903423079392879187682452030655271364744466139989901705301326408 : Int) * 1 * 1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) = N3.frac (144396385170374263762340918169555363777946818262252044725352296722189188333903423079392879187682452030655271364744466139989901705301326408) (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (73582500484371754217354184398686074319903355645094874693148091242836800902501676847329129731264083868096548241366976428715070407883737398882941698039515380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168898089903 : Int) * (538885945515478461129469940386716710190133140471250868080971099381583331583142021358414063609100340046623238615478406752948598179055041 : Int) * (73582500484371754217354184398686074319903355645094874693148091242836800902501676847329129731264083868096548241366976428715070407883737398882941698039515380859375 : Int) = (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 2367921345455 * 31074723248559911579013797280599620827874469862685405585389590591103243416030654131814155381621699587939089644404844300481132007855954495527587890625 := rfl
  have hBridge31 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) = N3.frac (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023) (73582500484371754217354184398686074319903355645094874693148091242836800902501676847329129731264083868096548241366976428715070407883737398882941698039515380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2367921345455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (168898089903 : Int) * (168898089903 : Int) * (5607051498261417449157025 : Int) = (28526564772881870549409 : Int) * 2367921345455 * 2367921345455 := rfl
  have hBridge36 : (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) = N3.frac (28526564772881870549409) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G022082P00LogY ^ 2) = (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogY) := pow_two q11EdgeS002G022082P00LogY
  have hBridge38 : (q11EdgeS002G022082P00LogY ^ 2) = N3.frac (28526564772881870549409) (5607051498261417449157025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5607051498261417449157025 - (28526564772881870549409 : Int) * 1) * (5607051498261417449157025 : Int) = (5578524933488535578607616 : Int) * 1 * 5607051498261417449157025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2)) = N3.frac (5578524933488535578607616) (5607051498261417449157025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (73582500484371754217354184398686074319903355645094874693148091242836800902501676847329129731264083868096548241366976428715070407883737398882941698039515380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5607051498261417449157025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (73208140454529171484494493531273508065092000236902325461440993377288123893156200148940201256737177679454289156035485593914068892507129309971524825907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5578524933488535578607616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 5607051498261417449157025 * (73208140454529171484494493531273508065092000236902325461440993377288123893156200148940201256737177679454289156035485593914068892507129309971524825907200000000000 : Int) = (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 73582500484371754217354184398686074319903355645094874693148091242836800902501676847329129731264083868096548241366976428715070407883737398882941698039515380859375 * (5578524933488535578607616 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))) = N3.frac (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023) (73208140454529171484494493531273508065092000236902325461440993377288123893156200148940201256737177679454289156035485593914068892507129309971524825907200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (73208140454529171484494493531273508065092000236902325461440993377288123893156200148940201256737177679454289156035485593914068892507129309971524825907200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * (36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 : Int) = (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 1 * 73208140454529171484494493531273508065092000236902325461440993377288123893156200148940201256737177679454289156035485593914068892507129309971524825907200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2)))) = N3.frac (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023) (36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G022082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G022082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((79275607355 : Int) * 1099511627776 - (1268409717679 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1268409717679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1268409717679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1268409717679 : Int) = (1 : Int) * 1099511627776 * (1268409717679 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) / q11EdgeS002G022082P00LogDown) = N3.frac (1) (1268409717679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((144396385170374263762340918169555363777946818262252044725352296722189188333903423079392879187682452030655271364744466139989901705301326408 : Int) * 36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 - (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875) * (2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000 : Int) = (402759417489266519164767854419117506341718794879210553546699578639800859190140747321310946734958992776734983146911199543735949543226602530411292012482364227332893 : Int) * 1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 * 36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) = N3.frac (402759417489266519164767854419117506341718794879210553546699578639800859190140747321310946734958992776734983146911199543735949543226602530411292012482364227332893) (2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G022082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((402759417489266519164767854419117506341718794879210553546699578639800859190140747321310946734958992776734983146911199543735949543226602530411292012482364227332893 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000) * (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Int) = (42090318955531795686832297381294765851105767430592872775127021847599717537785819403117313850687687970471151664339498432549086067408449565242668728393930687009487436065077 : Int) * 2818513407499373102153038000954030060506042009120739530265478245025592769886513705734197748384381340658990132507366195365691652361524478433903705797427200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogK : Rat) * L2.lo)) = N3.frac (42090318955531795686832297381294765851105767430592872775127021847599717537785819403117313850687687970471151664339498432549086067408449565242668728393930687009487436065077) (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((144396385170374263762340918169555363777946818262252044725352296722189188333903423079392879187682452030655271364744466139989901705301326408 : Int) * 36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 + (91016806873136440805905304914171729504685503382853056904006649826895409240215780442610564700949389882142442967246093191114714645583860406403351023 : Int) * 1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875) * (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) = (80551883497856107150605263486200323151735115465110855022844107602112815242842817842866787993029430960739785870590609895990581088315606839293342385396990068678087 : Int) * 1010486980377019919769555659422050177392738249383482088002173115033920594897938426865748777715821964690558971537531656942545218154638671875 * 36604070227264585742247246765636754032546000118451162730720496688644061946578100074470100628368588839727144578017742796957034446253564654985762412953600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) = N3.frac (80551883497856107150605263486200323151735115465110855022844107602112815242842817842866787993029430960739785870590609895990581088315606839293342385396990068678087) (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1268409717679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((80551883497856107150605263486200323151735115465110855022844107602112815242842817842866787993029430960739785870590609895990581088315606839293342385396990068678087 : Int) * 1268409717679 + (1 : Int) * 563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000) * (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) = (80551883498300524024461580343068243578094864049883750698132719209723298699457334055167333017153343028102748192009302252364401842556418160942019102596350068678087 : Int) * 563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 * 1268409717679 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) / q11EdgeS002G022082P00LogDown)) = N3.frac (80551883498300524024461580343068243578094864049883750698132719209723298699457334055167333017153343028102748192009302252364401842556418160942019102596350068678087) (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G022082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((80551883498300524024461580343068243578094864049883750698132719209723298699457334055167333017153343028102748192009302252364401842556418160942019102596350068678087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000) * (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Int) = (42090318955553632610300823495662172665100509631492445627324054088098322160517038928943260177744140604995049645881530409105766144894486876424604146413681029518524051412683 : Int) * 563702681499874620430607600190806012101208401824147906053095649005118553977302741146839549676876268131798026501473239073138330472304895686780741159485440000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) / q11EdgeS002G022082P00LogDown)) + ((q11EdgeS002G022082P00LogK : Rat) * L2.hi)) = N3.frac (42090318955553632610300823495662172665100509631492445627324054088098322160517038928943260177744140604995049645881530409105766144894486876424604146413681029518524051412683) (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1681364582652 : Int) * 27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 ≤ (42090318955531795686832297381294765851105767430592872775127021847599717537785819403117313850687687970471151664339498432549086067408449565242668728393930687009487436065077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16680893427675641704599095181716817175590995505096038510437629628908205284594429326811510067842768624540159608277788073999393097084185838311343979663508383333540536778752 rfl
  have hInt114 : (42090318955531795686832297381294765851105767430592872775127021847599717537785819403117313850687687970471151664339498432549086067408449565242668728393930687009487436065077 : Int) * 1099511627776 < ((1681364582652 : Int)+1) * 27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10843651567435423746114166546349882634038320990223683464811181357669849108828556080749014818723455405332790904489459927618689445508826646394746897264491616666459463221247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogK : Rat) * L2.lo))) = N3.frac (1681364582652) 1099511627776 := root129_rdn_cert (1681364582652 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1681364582654 : Int)-1) * 27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 < (42090318955553632610300823495662172665100509631492445627324054088098322160517038928943260177744140604995049645881530409105766144894486876424604146413681029518524051412683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13166299701063660165557640029003171782531837232034293162161897238171702665652560836699692010891229052507590201988523595524004484011231306607954711979885313765397661483007 rfl
  have hInt118 : (42090318955553632610300823495662172665100509631492445627324054088098322160517038928943260177744140604995049645881530409105766144894486876424604146413681029518524051412683 : Int) * 1099511627776 ≤ (1681364582654 : Int) * 27524544995111065450713261728066699809629316495319721975248810986578054393422985407560524886566224029872950512767248001618082542593012484706090876928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14358245294047405285155621699063528027097479263285428813086913748406351727770424570860832875674994977365360310778724406094078058581781178098136164948114686234602338516992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) / q11EdgeS002G022082P00LogDown)) + ((q11EdgeS002G022082P00LogK : Rat) * L2.hi))) = N3.frac (1681364582654) 1099511627776 := root129_rup_cert (1681364582654 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G022082P00LogPositive.lo = N3.frac (420341145663) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G022082P00LogPositive.hi = N3.frac (840682291327) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1681364582652 : Int) * 274877906944 = (420341145663 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogK : Rat) * L2.lo))) = q11EdgeS002G022082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1681364582654 : Int) * 549755813888 = (840682291327 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G022082P00LogY * q11EdgeS002G022082P00LogP6) / ((1 : Rat) - (q11EdgeS002G022082P00LogY ^ 2))))) + ((q11EdgeS002G022082P00LogUp - q11EdgeS002G022082P00LogDown) / q11EdgeS002G022082P00LogDown)) + ((q11EdgeS002G022082P00LogK : Rat) * L2.hi))) = q11EdgeS002G022082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G022082P00LogValue : QI := ⟨((420341145663 : Rat) / 274877906944), ((840682291327 : Rat) / 549755813888)⟩
theorem q11EdgeS002G022082P00LogValue_exact : logI q11EdgeS002G022082P00LogArgument = q11EdgeS002G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P00LogArgument q11EdgeS002G022082P00LogK q11EdgeS002G022082P00LogPositive q11EdgeS002G022082P00LogValue q11EdgeS002G022082P00LogK_exact q11EdgeS002G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00LogArgument = N3.frac (116797523997013390153854433475429384086773921) (25311268500262949416796221301077248025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25311268500262949416796221301077248025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25311268500262949416796221301077248024999999 rfl
  have hInt7 : (0 : Int) * 25311268500262949416796221301077248025000000 < (116797523997013390153854433475429384086773921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116797523997013390153854433475429384086773920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P00LogPositive.lo = N3.frac (420341145663) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G022082P00LogPositive.hi = N3.frac (840682291327) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G022082P00LogValue.lo = N3.frac (420341145663) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G022082P00LogValue.hi = N3.frac (840682291327) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (420341145663 : Int) * 274877906944 = (420341145663 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G022082P00LogPositive.lo = q11EdgeS002G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840682291327 : Int) * 549755813888 = (840682291327 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G022082P00LogPositive.hi = q11EdgeS002G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P00AtanMagnitude : Rat := ((1196620174411631562871 : Rat) / 100224243050000000000)
def q11EdgeS002G022082P00AtanReduced : Rat := ((100224243050000000000 : Rat) / 1196620174411631562871)
def q11EdgeS002G022082P00AtanRatio : Rat := ((100224243050000000000 : Rat) / 1196620174411631562871)
def q11EdgeS002G022082P00AtanDown : Rat := ((92090809577 : Rat) / 1099511627776)
def q11EdgeS002G022082P00AtanUp : Rat := ((46045404789 : Rat) / 549755813888)
def q11EdgeS002G022082P00AtanIndex : Nat := 0
theorem q11EdgeS002G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P00AtanArgument = q11EdgeS002G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P00AtanArgument = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100224243050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100224243049999999999 rfl
  have hInt5 : (0 : Int) * 100224243050000000000 ≤ (1196620174411631562871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196620174411631562871 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P00AtanMagnitude = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hInt8 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196620174411631562871 : Int) * 100224243050000000000 = (1196620174411631562871 : Int) * 100224243050000000000 := rfl
  have hBridge11 : q11EdgeS002G022082P00AtanArgument = q11EdgeS002G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P00AtanMagnitude = q11EdgeS002G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P00AtanMagnitude = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (100224243050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100224243049999999999 rfl
  have hInt5 : (1 : Int) * 100224243050000000000 < (1196620174411631562871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096395931361631562870 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (100224243050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 100224243050000000000 * (1196620174411631562871 : Int) = (100224243050000000000 : Int) * 1 * (1196620174411631562871 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P00AtanMagnitude) = N3.frac (100224243050000000000) (1196620174411631562871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P00AtanReduced = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hInt14 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (100224243050000000000 : Int) * 1196620174411631562871 = (100224243050000000000 : Int) * 1196620174411631562871 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P00AtanMagnitude) = q11EdgeS002G022082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P00AtanIndex_exact : atIdx q11EdgeS002G022082P00AtanReduced = q11EdgeS002G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P00AtanReduced = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1196620174411631562871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196620174411631562870 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (100224243050000000000 : Int) * 8 < (1 : Int) * 1196620174411631562871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394826230011631562870 rfl
  have hBridge13 : q11EdgeS002G022082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P00AtanIndex]
theorem q11EdgeS002G022082P00AtanRatio_exact : (q11EdgeS002G022082P00AtanReduced - (q11EdgeS002G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P00AtanReduced * ((q11EdgeS002G022082P00AtanIndex : Rat) / 4)) = q11EdgeS002G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P00AtanReduced = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((100224243050000000000 : Int) * 1 - (0 : Int) * 1196620174411631562871) * (1196620174411631562871 : Int) = (100224243050000000000 : Int) * 1196620174411631562871 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P00AtanReduced - ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (100224243050000000000) (1196620174411631562871) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100224243050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1196620174411631562871 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P00AtanReduced * ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P00AtanReduced * ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (100224243050000000000 : Int) * 1 * (1196620174411631562871 : Int) = (100224243050000000000 : Int) * 1196620174411631562871 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P00AtanReduced - ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P00AtanReduced * ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (100224243050000000000) (1196620174411631562871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P00AtanRatio = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hInt35 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1196620174411631562871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (100224243050000000000 : Int) * 1196620174411631562871 = (100224243050000000000 : Int) * 1196620174411631562871 := rfl
  have hBridge38 : ((q11EdgeS002G022082P00AtanReduced - ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P00AtanReduced * ((q11EdgeS002G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P00AtanDown_exact : rdn q11EdgeS002G022082P00AtanRatio = q11EdgeS002G022082P00AtanDown := by
  have hBridge1 : q11EdgeS002G022082P00AtanRatio = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hInt2 : 0 < (1196620174411631562871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92090809577 : Int) * 1196620174411631562871 ≤ (100224243050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784864686563835584433 rfl
  have hInt4 : (100224243050000000000 : Int) * 1099511627776 < ((92090809577 : Int)+1) * 1196620174411631562871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411755487847795978437 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P00AtanRatio) = N3.frac (92090809577) 1099511627776 := root129_rdn_cert (92090809577 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92090809577 : Int) * 1099511627776 = (92090809577 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P00AtanRatio) = q11EdgeS002G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P00AtanUp_exact : rup q11EdgeS002G022082P00AtanRatio = q11EdgeS002G022082P00AtanUp := by
  have hBridge1 : q11EdgeS002G022082P00AtanRatio = N3.frac (100224243050000000000) (1196620174411631562871) := rfl
  have hInt2 : 0 < (1196620174411631562871 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92090809578 : Int)-1) * 1196620174411631562871 < (100224243050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784864686563835584432 rfl
  have hInt4 : (100224243050000000000 : Int) * 1099511627776 ≤ (92090809578 : Int) * 1196620174411631562871 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411755487847795978438 rfl
  have hBridge5 : (rup q11EdgeS002G022082P00AtanRatio) = N3.frac (92090809578) 1099511627776 := root129_rup_cert (92090809578 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P00AtanUp = N3.frac (46045404789) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92090809578 : Int) * 549755813888 = (46045404789 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P00AtanRatio) = q11EdgeS002G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P00AtanH0 : Rat := ((8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G022082P00AtanH1 : Rat := ((2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G022082P00AtanH2 : Rat := ((1218322981005388000496750273366687194798658437242348986285055219189508511413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G022082P00AtanH3 : Rat := ((143903746251140540309808029004995904862898978074399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082P00AtanH4 : Rat := ((13221857560883995447497575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P00AtanP1 : Rat := ((8480717208547274918929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082P00AtanP2 : Rat := ((71922564371349882909235460297352743522507041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082P00AtanP3 : Rat := ((609954929346956069762634561287005688036941718854457298750106679089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082P00AtanP4 : Rat := ((5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082P00AtanP5 : Rat := ((43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082P00AtanP6 : Rat := ((372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082P00AtanH6_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 6 0 = q11EdgeS002G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P00AtanH5_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 5 1 = q11EdgeS002G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8480717208547274918929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH6)) = q11EdgeS002G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 5 0 q11EdgeS002G022082P00AtanH6 q11EdgeS002G022082P00AtanH5 q11EdgeS002G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a90ad6499371db9e : q11EdgeS002G022082P00AtanH4 = N3.frac (13221857560883995447497575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanH4_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 4 2 = q11EdgeS002G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH4 = N3.frac (13221857560883995447497575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a90ad6499371db9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8480717208547274918929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8480717208547274918929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH5) = N3.frac (-8480717208547274918929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8480717208547274918929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13221857560883995447497575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH5)) = N3.frac (13221857560883995447497575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13221857560883995447497575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13221857560883995447497575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH5)) = q11EdgeS002G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 4 1 q11EdgeS002G022082P00AtanH5 q11EdgeS002G022082P00AtanH4 q11EdgeS002G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aed440cf5070b1af : q11EdgeS002G022082P00AtanH3 = N3.frac (143903746251140540309808029004995904862898978074399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanH3_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 3 3 = q11EdgeS002G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH3 = N3.frac (143903746251140540309808029004995904862898978074399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aed440cf5070b1af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH4 = N3.frac (13221857560883995447497575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a90ad6499371db9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8480717208547274918929 : Int) * (13221857560883995447497575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-112130834945549798908109919130873440434049097175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH4) = N3.frac (-112130834945549798908109919130873440434049097175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-112130834945549798908109919130873440434049097175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143903746251140540309808029004995904862898978074399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH4)) = N3.frac (143903746251140540309808029004995904862898978074399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143903746251140540309808029004995904862898978074399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143903746251140540309808029004995904862898978074399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH4)) = q11EdgeS002G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 3 2 q11EdgeS002G022082P00AtanH4 q11EdgeS002G022082P00AtanH3 q11EdgeS002G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7903d9fc138eb612 : q11EdgeS002G022082P00AtanH2 = N3.frac (1218322981005388000496750273366687194798658437242348986285055219189508511413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanH2_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 2 4 = q11EdgeS002G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH2 = N3.frac (1218322981005388000496750273366687194798658437242348986285055219189508511413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7903d9fc138eb612
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH3 = N3.frac (143903746251140540309808029004995904862898978074399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aed440cf5070b1af
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8480717208547274918929 : Int) * (143903746251140540309808029004995904862898978074399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1220406977206467980894978929631067333957580658490990338643575661255398671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH3) = N3.frac (-1220406977206467980894978929631067333957580658490990338643575661255398671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1220406977206467980894978929631067333957580658490990338643575661255398671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218322981005388000496750273366687194798658437242348986285055219189508511413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH3)) = N3.frac (1218322981005388000496750273366687194798658437242348986285055219189508511413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218322981005388000496750273366687194798658437242348986285055219189508511413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218322981005388000496750273366687194798658437242348986285055219189508511413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH3)) = q11EdgeS002G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 2 3 q11EdgeS002G022082P00AtanH3 q11EdgeS002G022082P00AtanH2 q11EdgeS002G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_983021c33e0fc6aa : q11EdgeS002G022082P00AtanH1 = N3.frac (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanH1_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 1 5 = q11EdgeS002G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH1 = N3.frac (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983021c33e0fc6aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH2 = N3.frac (1218322981005388000496750273366687194798658437242348986285055219189508511413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7903d9fc138eb612
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8480717208547274918929 : Int) * (1218322981005388000496750273366687194798658437242348986285055219189508511413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10332252670581008767188563916303616604466943026458315341048792166405355573768920090574905046236677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH2) = N3.frac (-10332252670581008767188563916303616604466943026458315341048792166405355573768920090574905046236677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10332252670581008767188563916303616604466943026458315341048792166405355573768920090574905046236677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH2)) = N3.frac (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH2)) = q11EdgeS002G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 1 4 q11EdgeS002G022082P00AtanH2 q11EdgeS002G022082P00AtanH1 q11EdgeS002G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2a4209b98af157c7 : q11EdgeS002G022082P00AtanH0 = N3.frac (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanH0_exact : hsum (-q11EdgeS002G022082P00AtanDown ^ 2) 0 6 = q11EdgeS002G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge8 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (-8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P00AtanH0 = N3.frac (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a4209b98af157c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P00AtanH1 = N3.frac (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_983021c33e0fc6aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8480717208547274918929 : Int) * (2456732773818070136399061506709529075761656780295475633947784264868258427702870915185946305365508603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-20834855911720987496731929702694943048464360477730944546728612580774137614585719275306673039486232338363196222419677046187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH1) = N3.frac (-20834855911720987496731929702694943048464360477730944546728612580774137614585719275306673039486232338363196222419677046187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-20834855911720987496731929702694943048464360477730944546728612580774137614585719275306673039486232338363196222419677046187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH1)) = N3.frac (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P00AtanDown ^ 2)) * q11EdgeS002G022082P00AtanH1)) = q11EdgeS002G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P00AtanDown ^ 2) 0 5 q11EdgeS002G022082P00AtanH1 q11EdgeS002G022082P00AtanH0 q11EdgeS002G022082P00AtanH1_exact hBridge33
theorem q11EdgeS002G022082P00AtanP0_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5033540c1397919 : q11EdgeS002G022082P00AtanP1 = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP1_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP1 = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5033540c1397919
  have hBridge2 : q11EdgeS002G022082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP0 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8480717208547274918929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8480717208547274918929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP0 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 0 q11EdgeS002G022082P00AtanP0 q11EdgeS002G022082P00AtanP1 q11EdgeS002G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_144e590e8404cb80 : q11EdgeS002G022082P00AtanP2 = N3.frac (71922564371349882909235460297352743522507041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP2_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP2 = N3.frac (71922564371349882909235460297352743522507041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_144e590e8404cb80
  have hBridge2 : q11EdgeS002G022082P00AtanP1 = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5033540c1397919
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8480717208547274918929 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71922564371349882909235460297352743522507041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP1 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (71922564371349882909235460297352743522507041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71922564371349882909235460297352743522507041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71922564371349882909235460297352743522507041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP1 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 1 q11EdgeS002G022082P00AtanP1 q11EdgeS002G022082P00AtanP2 q11EdgeS002G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97f077dd69c2c223 : q11EdgeS002G022082P00AtanP3 = N3.frac (609954929346956069762634561287005688036941718854457298750106679089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP3_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP3 = N3.frac (609954929346956069762634561287005688036941718854457298750106679089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97f077dd69c2c223
  have hBridge2 : q11EdgeS002G022082P00AtanP2 = N3.frac (71922564371349882909235460297352743522507041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_144e590e8404cb80
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71922564371349882909235460297352743522507041 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (609954929346956069762634561287005688036941718854457298750106679089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP2 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (609954929346956069762634561287005688036941718854457298750106679089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (609954929346956069762634561287005688036941718854457298750106679089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (609954929346956069762634561287005688036941718854457298750106679089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP2 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 2 q11EdgeS002G022082P00AtanP2 q11EdgeS002G022082P00AtanP3 q11EdgeS002G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8fae94f75d4c63bb : q11EdgeS002G022082P00AtanP4 = N3.frac (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP4_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP4 = N3.frac (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fae94f75d4c63bb
  have hBridge2 : q11EdgeS002G022082P00AtanP3 = N3.frac (609954929346956069762634561287005688036941718854457298750106679089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97f077dd69c2c223
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (609954929346956069762634561287005688036941718854457298750106679089 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP3 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP3 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 3 q11EdgeS002G022082P00AtanP3 q11EdgeS002G022082P00AtanP4 q11EdgeS002G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e8b22c7b9013d61c : q11EdgeS002G022082P00AtanP5 = N3.frac (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP5_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP5 = N3.frac (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8b22c7b9013d61c
  have hBridge2 : q11EdgeS002G022082P00AtanP4 = N3.frac (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fae94f75d4c63bb
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5172855265750967577764722705314510063130570894603673205354397634109573029340533894575681 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP4 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP4 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 4 q11EdgeS002G022082P00AtanP4 q11EdgeS002G022082P00AtanP5 q11EdgeS002G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f90dba5d03235d04 : q11EdgeS002G022082P00AtanP6 = N3.frac (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanP6_exact : (q11EdgeS002G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P00AtanP6 = N3.frac (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f90dba5d03235d04
  have hBridge2 : q11EdgeS002G022082P00AtanP5 = N3.frac (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8b22c7b9013d61c
  have hBridge3 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92090809577 : Int) * (92090809577 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8480717208547274918929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P00AtanDown ^ 2) = (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanDown) := pow_two q11EdgeS002G022082P00AtanDown
  have hBridge10 : (q11EdgeS002G022082P00AtanDown ^ 2) = N3.frac (8480717208547274918929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43869522669578617725594673553733574666067762988976463550943270011113481281381900676370381340506130452129965649 : Int) * (8480717208547274918929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P00AtanP5 * (q11EdgeS002G022082P00AtanDown ^ 2)) = N3.frac (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P00AtanP5 * (q11EdgeS002G022082P00AtanDown ^ 2)) = q11EdgeS002G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P00AtanDown ^ 2) 5 q11EdgeS002G022082P00AtanP5 q11EdgeS002G022082P00AtanP6 q11EdgeS002G022082P00AtanP5_exact hBridge19
def q11EdgeS002G022082P00AtanSeries : QI := ⟨((993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Rat) / (3465 * 2 ^ 520)), ((993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G022082P00AtanShifted : QI := ⟨((993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Rat) / (3465 * 2 ^ 520)), ((993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS002G022082P00AtanPositive : QI := ⟨((337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Rat) / (66089630126953125 * 2 ^ 520)), ((337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS002G022082P00AtanValue : QI := ⟨((408808114087 : Rat) / 274877906944), ((817616228175 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c5a9ed83d8bce96c : q11EdgeS002G022082P00AtanSeries.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_48ffb2bee93c1bf5 : q11EdgeS002G022082P00AtanSeries.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanSeries_exact : atser q11EdgeS002G022082P00AtanRatio = q11EdgeS002G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P00AtanRatio q11EdgeS002G022082P00AtanDown q11EdgeS002G022082P00AtanUp q11EdgeS002G022082P00AtanH0 q11EdgeS002G022082P00AtanP6 q11EdgeS002G022082P00AtanSeries
    q11EdgeS002G022082P00AtanDown_exact q11EdgeS002G022082P00AtanUp_exact q11EdgeS002G022082P00AtanH0_exact q11EdgeS002G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00AtanDown = N3.frac (92090809577) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P00AtanUp = N3.frac (46045404789) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P00AtanH0 = N3.frac (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2a4209b98af157c7
  have hBridge7 : q11EdgeS002G022082P00AtanP6 = N3.frac (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f90dba5d03235d04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92090809577 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92090809577 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92090809577 : Int) * (8926660971659417275661028001287741201503966211675528527411506057832569872673769020116414476076191353587041294663150387501653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (822063435699525190031683846466654285772158938409653171728684229090641141492947198674422607888338760086598095761659728694328487195730781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) = N3.frac (822063435699525190031683846466654285772158938409653171728684229090641141492947198674422607888338760086598095761659728694328487195730781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92090809577 : Int) * (372045015834650170916752135710657546655307493675315811980481855425572053500611662483128370745700978668973726818940113057928029869921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34261926707300718608305124449038225698491915656434640306431689788700000275217684862759169765588606317986998394499031908584501368921662891033417 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) = N3.frac (34261926707300718608305124449038225698491915656434640306431689788700000275217684862759169765588606317986998394499031908584501368921662891033417) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34261926707300718608305124449038225698491915656434640306431689788700000275217684862759169765588606317986998394499031908584501368921662891033417 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2635532823638516816023471111464478899883993512033433869725514599130769251939821912519936135814508178306692184192233223737269336070897145464109 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat)) = N3.frac (2635532823638516816023471111464478899883993512033433869725514599130769251939821912519936135814508178306692184192233223737269336070897145464109) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((822063435699525190031683846466654285772158938409653171728684229090641141492947198674422607888338760086598095761659728694328487195730781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2635532823638516816023471111464478899883993512033433869725514599130769251939821912519936135814508178306692184192233223737269336070897145464109 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) - ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat))) = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((822063435699525190031683846466654285772158938409653171728684229090641141492947198674422607888338760086598095761659728694328487195730781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2635532823638516816023471111464478899883993512033433869725514599130769251939821912519936135814508178306692184192233223737269336070897145464109 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (993813712778275631431540686009452586923125430604586673596448536350602144154024913085229899358250421050290307005708217310402409915295134502411824684946307141141 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) + ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat))) = N3.frac (993813712778275631431540686009452586923125430604586673596448536350602144154024913085229899358250421050290307005708217310402409915295134502411824684946307141141) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46045404789 : Int) * 1099511627776 - (92090809577 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082P00AtanUp - q11EdgeS002G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((993813712778275631431540686009452586923125430604586673596448536350602144154024913085229899358250421050290307005708217310402409915295134502411824684946307141141 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) + ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P00AtanUp - q11EdgeS002G022082P00AtanDown)) = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P00AtanSeries.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a9ed83d8bce96c
  have hBridge52 : q11EdgeS002G022082P00AtanSeries.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ffb2bee93c1bf5
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) - ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat))) = q11EdgeS002G022082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanH0) + ((q11EdgeS002G022082P00AtanDown * q11EdgeS002G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P00AtanUp - q11EdgeS002G022082P00AtanDown)) = q11EdgeS002G022082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9dafc988b2e35107 : q11EdgeS002G022082P00AtanShifted.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_723aa29bffdfcc47 : q11EdgeS002G022082P00AtanShifted.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanShifted_exact : atanS q11EdgeS002G022082P00AtanReduced = q11EdgeS002G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P00AtanReduced q11EdgeS002G022082P00AtanRatio q11EdgeS002G022082P00AtanIndex q11EdgeS002G022082P00AtanSeries q11EdgeS002G022082P00AtanShifted
    q11EdgeS002G022082P00AtanIndex_exact q11EdgeS002G022082P00AtanRatio_exact q11EdgeS002G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00AtanSeries.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5a9ed83d8bce96c
  have hBridge5 : q11EdgeS002G022082P00AtanSeries.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ffb2bee93c1bf5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P00AtanSeries.lo) = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P00AtanSeries.hi) = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P00AtanShifted.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dafc988b2e35107
  have hBridge17 : q11EdgeS002G022082P00AtanShifted.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723aa29bffdfcc47
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P00AtanSeries.lo) = q11EdgeS002G022082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P00AtanSeries.hi) = q11EdgeS002G022082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17db934cd80f5cb6 : q11EdgeS002G022082P00AtanPositive.lo = N3.frac (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39d74571c9b73cf0 : q11EdgeS002G022082P00AtanPositive.hi = N3.frac (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P00AtanPositive_exact : atanP q11EdgeS002G022082P00AtanMagnitude = q11EdgeS002G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P00AtanMagnitude q11EdgeS002G022082P00AtanReduced q11EdgeS002G022082P00AtanShifted q11EdgeS002G022082P00AtanPositive
    q11EdgeS002G022082P00AtanReduced_exact q11EdgeS002G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00AtanMagnitude = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100224243050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100224243049999999999 rfl
  have hInt7 : (1 : Int) * 100224243050000000000 < (1196620174411631562871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1096395931361631562870 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P00AtanShifted.lo = N3.frac (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9dafc988b2e35107
  have hBridge24 : q11EdgeS002G022082P00AtanShifted.hi = N3.frac (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_723aa29bffdfcc47
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (993813712789092490158385599091189821324358751854005566160782661388329123019126826160240387231967281697405306685777017626738083863627861738140558593532602600981 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P00AtanShifted.hi) = N3.frac (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (993813712778257367189072871087917544268322981765810477521410144653884946337852936854313956392396657892869112464032551933565957739054635225912853367728240865771 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P00AtanShifted.lo) = N3.frac (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P00AtanPositive.lo = N3.frac (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17db934cd80f5cb6
  have hBridge46 : q11EdgeS002G022082P00AtanPositive.hi = N3.frac (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39d74571c9b73cf0
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P00AtanShifted.hi) = q11EdgeS002G022082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P00AtanShifted.lo) = q11EdgeS002G022082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P00AtanValue_exact : atanI q11EdgeS002G022082P00AtanArgument = q11EdgeS002G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P00AtanArgument q11EdgeS002G022082P00AtanMagnitude q11EdgeS002G022082P00AtanPositive q11EdgeS002G022082P00AtanValue
    q11EdgeS002G022082P00AtanMagnitude_exact q11EdgeS002G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00AtanArgument = N3.frac (1196620174411631562871) (100224243050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (100224243050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100224243049999999999 rfl
  have hInt7 : (0 : Int) * 100224243050000000000 ≤ (1196620174411631562871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1196620174411631562871 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P00AtanPositive.lo = N3.frac (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17db934cd80f5cb6
  have hBridge10 : q11EdgeS002G022082P00AtanPositive.hi = N3.frac (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39d74571c9b73cf0
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1635232456348 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130579152024908738560134783831573369596900107766593002045353633426704207265378986485024419491436692846251748263184925015400108299700030506018369785460960172316365288441380864 rfl
  have hInt13 : (337373322789652513234614361588610741316745032749048036228395928326654263205036938683105015194435113954776862816532057005215292722367328077668652441093089181297354231512432639 : Int) * 1099511627776 < ((1635232456348 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96266817102293893031779262158579251651713186024191387865838458382357864825464960168386197906748465244304698946854987905538647578929827232577297176482796627683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P00AtanPositive.lo) = N3.frac (1635232456348) 1099511627776 := root129_rdn_cert (1635232456348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1635232456350 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130962182198206272390779398882697295798826050556862175474183572468040574959558680074422368274996500788892343828776194986083255814937068815066410914501582980452188709084725247 rfl
  have hInt17 : (337373322789859176805567330905744715081394738364286944183259839002121478929794198605535457979044962346425114676368145486654176607216913218754740134247460579502852402747932673 : Int) * 1099511627776 ≤ (1635232456350 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95883786928996359201134647107455325449787243233922214437008519341021497131285266578988249123188657301664103381263717934855500063692788923529256047442173819547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS002G022082P00AtanPositive.hi) = N3.frac (1635232456350) 1099511627776 := root129_rup_cert (1635232456350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P00AtanValue.lo = N3.frac (408808114087) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G022082P00AtanValue.hi = N3.frac (817616228175) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1635232456348 : Int) * 274877906944 = (408808114087 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P00AtanPositive.lo) = q11EdgeS002G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1635232456350 : Int) * 549755813888 = (817616228175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P00AtanPositive.hi) = q11EdgeS002G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P00 : EV := ⟨⟨((-65218955611 : Rat) / 274877906944), ((-32609477805 : Rat) / 137438953472)⟩, ⟨((420341145663 : Rat) / 549755813888), ((840682291327 : Rat) / 1099511627776)⟩, ⟨((408808114087 : Rat) / 274877906944), ((817616228175 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G022082P00AtU_exact : edge q11EdgeS002G022082P00U q11EdgeS002G022082Y = q11EdgeS002G022082P00 := by
  refine q11Edge082_exact q11EdgeS002G022082P00U q11EdgeS002G022082Y q11EdgeS002G022082P00LogArgument q11EdgeS002G022082P00AtanArgument q11EdgeS002G022082P00LogValue q11EdgeS002G022082P00AtanValue q11EdgeS002G022082P00
    q11EdgeS002G022082P00LogArgument_exact q11EdgeS002G022082P00AtanArgument_exact q11EdgeS002G022082P00LogValue_exact q11EdgeS002G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P00U = N3.frac (10769581569704684065839) (5031030560458060805000) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (5031030560458060805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031030560458060804999 rfl
  have hInt18 : (0 : Int) * 5031030560458060805000 ≤ (10769581569704684065839 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10769581569704684065839 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P00LogValue.lo = N3.frac (420341145663) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G022082P00LogValue.hi = N3.frac (840682291327) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (420341145663 : Int) * (549755813888 : Int) = (420341145663 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) = N3.frac (420341145663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (840682291327 : Int) * (1099511627776 : Int) = (840682291327 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) = N3.frac (840682291327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P00AtanValue.lo = N3.frac (408808114087) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G022082P00AtanValue.hi = N3.frac (817616228175) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((420341145663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-129414668225 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-129414668225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110633532018400880317718698393600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10769581569704684065839 : Int) * (-129414668225 : Int) * (110633532018400880317718698393600 : Int) = (-55749673030616255984359929650631 : Int) * 5031030560458060805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-55749673030616255984359929650631) (110633532018400880317718698393600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (408808114087 : Int) * (2160811172234392193705443328 : Int) = (576175553255638361887734375 : Int) * 1006206112091612161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.lo) = N3.frac (576175553255638361887734375) (2160811172234392193705443328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110633532018400880317718698393600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160811172234392193705443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110633532018400880317718698393600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-55749673030616255984359929650631 : Int) * 2160811172234392193705443328 + (576175553255638361887734375 : Int) * 110633532018400880317718698393600) * (110633532018400880317718698393600 : Int) = (-26249484703927571855707929650631 : Int) * 110633532018400880317718698393600 * 2160811172234392193705443328 := rfl
  have hBridge57 : ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.lo)) = N3.frac (-26249484703927571855707929650631) (110633532018400880317718698393600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((840682291327 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-258829336449 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-258829336449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10769581569704684065839 : Int) * (-258829336449 : Int) * (5531676600920044015885934919680000 : Int) = (-2787483651520043217648291798465711 : Int) * 5031030560458060805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2787483651520043217648291798465711) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (817616228175 : Int) * (4321622344468784387410886656 : Int) = (1152351106512686127193359375 : Int) * 1006206112091612161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.hi) = N3.frac (1152351106512686127193359375) (4321622344468784387410886656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4321622344468784387410886656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5531676600920044015885934919680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2787483651520043217648291798465711 : Int) * 4321622344468784387410886656 + (1152351106512686127193359375 : Int) * 5531676600920044015885934919680000) * (5531676600920044015885934919680000 : Int) = (-1312474235183804974840791798465711 : Int) * 5531676600920044015885934919680000 * 4321622344468784387410886656 := rfl
  have hBridge77 : ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.hi)) = N3.frac (-1312474235183804974840791798465711) (5531676600920044015885934919680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110633532018400880317718698393600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-260875822444 : Int) * 110633532018400880317718698393600 ≤ (-26249484703927571855707929650631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88319043101846742271395830431744 rfl
  have hInt80 : (-26249484703927571855707929650631 : Int) * 1099511627776 < ((-260875822444 : Int)+1) * 110633532018400880317718698393600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22314488916554138046322867961855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.lo))) = N3.frac (-260875822444) 1099511627776 := root129_rdn_cert (-260875822444 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5531676600920044015885934919680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-260875822440 : Int)-1) * 5531676600920044015885934919680000 < (-1312474235183804974840791798465711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1645761485638024639976835607691263 rfl
  have hInt84 : (-1312474235183804974840791798465711 : Int) * 1099511627776 ≤ (-260875822440 : Int) * 5531676600920044015885934919680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3885915115282019375909099311988736 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.hi))) = N3.frac (-260875822440) 1099511627776 := root129_rup_cert (-260875822440 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P00.g.lo = N3.frac (-65218955611) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-260875822444 : Int) * 274877906944 = (-65218955611 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.lo))) = q11EdgeS002G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P00.g.hi = N3.frac (-32609477805) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-260875822440 : Int) * 137438953472 = (-32609477805 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P00AtanValue.hi))) = q11EdgeS002G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P00.l.lo = N3.frac (420341145663) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (420341145663 : Int) * 549755813888 = (420341145663 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.lo) = q11EdgeS002G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P00.l.hi = N3.frac (840682291327) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (840682291327 : Int) * 1099511627776 = (840682291327 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P00LogValue.hi) = q11EdgeS002G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P00.a.lo = N3.frac (408808114087) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408808114087 : Int) * 274877906944 = (408808114087 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G022082P00AtanValue.lo = q11EdgeS002G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P00.a.hi = N3.frac (817616228175) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817616228175 : Int) * 549755813888 = (817616228175 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G022082P00AtanValue.hi = q11EdgeS002G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P00_exact : edge (q11EdgeS002G022082X - pinnedEdge 0) q11EdgeS002G022082Y = q11EdgeS002G022082P00 := by
  rw [q11EdgeS002G022082P00U_exact]
  exact q11EdgeS002G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
