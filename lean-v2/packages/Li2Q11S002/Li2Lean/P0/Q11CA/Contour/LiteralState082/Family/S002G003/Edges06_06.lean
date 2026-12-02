/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P06U : Rat := ((1752086769002246322849 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082P06LogArgument : Rat := ((3103508244638335172235900615728341939476801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082P06AtanArgument : Rat := ((584028923000748774283 : Rat) / 61192046075000000000)
theorem q11EdgeS002G003082P06U_exact : q11EdgeS002G003082X - pinnedEdge 6 = q11EdgeS002G003082P06U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (32 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (1752086769002246322849 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 6) = N3.frac (1752086769002246322849) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P06U = N3.frac (1752086769002246322849) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1752086769002246322849 : Int) * 1255141045903107005000 = (1752086769002246322849 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 6) = q11EdgeS002G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P06LogArgument_exact : q11EdgeS002G003082P06U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P06LogArgument := by
  have hBridge1 : q11EdgeS002G003082P06U = N3.frac (1752086769002246322849) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1752086769002246322849 : Int) * (1752086769002246322849 : Int) * (1575379045110745365820642712480070025000000 : Int) = (3069808046112730866085275615728341939476801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082P06U * q11EdgeS002G003082P06U) = N3.frac (3069808046112730866085275615728341939476801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06U ^ 2) = (q11EdgeS002G003082P06U * q11EdgeS002G003082P06U) := pow_two q11EdgeS002G003082P06U
  have hBridge8 : (q11EdgeS002G003082P06U ^ 2) = N3.frac (3069808046112730866085275615728341939476801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3069808046112730866085275615728341939476801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P06U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P06LogArgument = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 = (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P06U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P06AtanArgument_exact : q11EdgeS002G003082P06U / q11EdgeS002G003082Y = q11EdgeS002G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P06U = N3.frac (1752086769002246322849) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1752086769002246322849 : Int) * 251028209180621401 * (61192046075000000000 : Int) = (584028923000748774283 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P06U / q11EdgeS002G003082Y) = N3.frac (584028923000748774283) (61192046075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P06AtanArgument = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hInt10 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (584028923000748774283 : Int) * 61192046075000000000 = (584028923000748774283 : Int) * 61192046075000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P06U / q11EdgeS002G003082Y) = q11EdgeS002G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P06LogK : Int := 1
def q11EdgeS002G003082P06LogDown : Rat := ((270755743869 : Rat) / 274877906944)
def q11EdgeS002G003082P06LogUp : Rat := ((1083022975477 : Rat) / 1099511627776)
def q11EdgeS002G003082P06LogY : Rat := ((-4122163075 : Rat) / 545633650813)
theorem q11EdgeS002G003082P06LogK_exact : logRed q11EdgeS002G003082P06LogArgument = q11EdgeS002G003082P06LogK := by
  have hBridge1 : q11EdgeS002G003082P06LogArgument = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-561137769515650366407582661597224708236799 : Int) * 3103508244638335172235900615728341939476801 + (1105445511335568010155771948432831627126211 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P06LogArgument.num = (3103508244638335172235900615728341939476801 : Int) ∧ q11EdgeS002G003082P06LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-561137769515650366407582661597224708236799) (1105445511335568010155771948432831627126211) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3103508244638335172235900615728341939476801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3103508244638335172235900615728341939476801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3103508244638335172235900615728341939476801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3103508244638335172235900615728341939476801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P06LogArgument / pow2z (1 : Int)) = N3.frac (3103508244638335172235900615728341939476801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3150758090221490731641285424960140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150758090221490731641285424960140049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3103508244638335172235900615728341939476801 : Int) * 3 ≤ (4 : Int) * 3150758090221490731641285424960140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3292507626970957409857439852655534381569597 rfl
  have hBridge42 : (q11EdgeS002G003082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3150758090221490731641285424960140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150758090221490731641285424960140049999999 rfl
  have hInt45 : (2 : Int) * 3150758090221490731641285424960140050000000 ≤ (3103508244638335172235900615728341939476801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3009008553472024053425130997264745718430403 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3103508244638335172235900615728341939476801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G003082P06LogDown_exact : rdn (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK) = q11EdgeS002G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogArgument = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3103508244638335172235900615728341939476801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK) = N3.frac (3103508244638335172235900615728341939476801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3150758090221490731641285424960140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083022975476 : Int) * 3150758090221490731641285424960140050000000 ≤ (3103508244638335172235900615728341939476801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1774177573267245439107918042990927499224576 rfl
  have hInt18 : (3103508244638335172235900615728341939476801 : Int) * 1099511627776 < ((1083022975476 : Int)+1) * 3150758090221490731641285424960140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1376580516954245292533367381969212550775423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK)) = N3.frac (1083022975476) 1099511627776 := root129_rdn_cert (1083022975476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P06LogDown = N3.frac (270755743869) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083022975476 : Int) * 274877906944 = (270755743869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK)) = q11EdgeS002G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P06LogUp_exact : rup (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK) = q11EdgeS002G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogArgument = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3103508244638335172235900615728341939476801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (3103508244638335172235900615728341939476801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK) = N3.frac (3103508244638335172235900615728341939476801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3150758090221490731641285424960140050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083022975477 : Int)-1) * 3150758090221490731641285424960140050000000 < (3103508244638335172235900615728341939476801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1774177573267245439107918042990927499224575 rfl
  have hInt18 : (3103508244638335172235900615728341939476801 : Int) * 1099511627776 ≤ (1083022975477 : Int) * 3150758090221490731641285424960140050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1376580516954245292533367381969212550775424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK)) = N3.frac (1083022975477) 1099511627776 := root129_rup_cert (1083022975477 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P06LogUp = N3.frac (1083022975477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083022975477 : Int) * 1099511627776 = (1083022975477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P06LogArgument / pow2z q11EdgeS002G003082P06LogK)) = q11EdgeS002G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P06LogY_exact : logCoordinate q11EdgeS002G003082P06LogDown = q11EdgeS002G003082P06LogY := by
  have hBridge1 : q11EdgeS002G003082P06LogDown = N3.frac (270755743869) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((270755743869 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-4122163075 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P06LogDown - (1 : Rat)) = N3.frac (-4122163075) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((270755743869 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (545633650813 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P06LogDown + (1 : Rat)) = N3.frac (545633650813) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4122163075 : Int) * 274877906944 * (545633650813 : Int) = (-4122163075 : Int) * 274877906944 * (545633650813 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P06LogDown - (1 : Rat)) / (q11EdgeS002G003082P06LogDown + (1 : Rat))) = N3.frac (-4122163075) (545633650813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P06LogDown = ((q11EdgeS002G003082P06LogDown - (1 : Rat)) / (q11EdgeS002G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P06LogDown = N3.frac (-4122163075) (545633650813) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt23 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4122163075 : Int) * 545633650813 = (-4122163075 : Int) * 545633650813 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P06LogDown = q11EdgeS002G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P06LogH0 : Rat := ((1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732 : Rat) / 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357)
def q11EdgeS002G003082P06LogH1 : Rat := ((1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351 : Rat) / 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053)
def q11EdgeS002G003082P06LogH2 : Rat := ((18287646593376628972490631950326138287129075438114463917674087065521135712 : Rat) / 91434505194324571220654177905439955016523832600466390665309064760339569185)
def q11EdgeS002G003082P06LogH3 : Rat := ((8775241168174359325704870239259296775252476084639 : Rat) / 61423961324536651196588240600896725957798259739973)
def q11EdgeS002G003082P06LogH4 : Rat := ((3275029819950503012271284 : Rat) / 29473892009052758740535931)
def q11EdgeS002G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P06LogP1 : Rat := ((16992228416893455625 : Rat) / 297716080899522815560969)
def q11EdgeS002G003082P06LogP2 : Rat := ((288735826571881473175918342953844140625 : Rat) / 88634864826171213847890679077773053330156218961)
def q11EdgeS002G003082P06LogP3 : Rat := ((4906265117249944883473453403078254640816016162814697265625 : Rat) / 26388024587106658360939156682666653684422462510957111303119499209333209)
def q11EdgeS002G003082P06LogP4 : Rat := ((83368377546147615390139671484517546860513442193714605650148332104644775390625 : Rat) / 7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521)
def q11EdgeS002G003082P06LogP5 : Rat := ((1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625 : Rat) / 2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849)
def q11EdgeS002G003082P06LogP6 : Rat := ((24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625 : Rat) / 696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681)
theorem q11EdgeS002G003082P06LogH6_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 6 0 = q11EdgeS002G003082P06LogH6 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P06LogH5_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 5 1 = q11EdgeS002G003082P06LogH5 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 297716080899522815560969 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH6)) = q11EdgeS002G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 5 0 q11EdgeS002G003082P06LogH6 q11EdgeS002G003082P06LogH5 q11EdgeS002G003082P06LogH6_exact hBridge32
theorem q11EdgeS002G003082P06LogH4_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 4 2 = q11EdgeS002G003082P06LogH4 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH4 = N3.frac (3275029819950503012271284) (29473892009052758740535931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3274876889894750971170659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (1 : Int) * (3274876889894750971170659 : Int) = (16992228416893455625 : Int) * 297716080899522815560969 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH5) = N3.frac (16992228416893455625) (3274876889894750971170659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3274876889894750971170659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29473892009052758740535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3274876889894750971170659 + (16992228416893455625 : Int) * 9) * (29473892009052758740535931 : Int) = (3275029819950503012271284 : Int) * 9 * 3274876889894750971170659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH5)) = N3.frac (3275029819950503012271284) (29473892009052758740535931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29473892009052758740535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29473892009052758740535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3275029819950503012271284 : Int) * 29473892009052758740535931 = (3275029819950503012271284 : Int) * 29473892009052758740535931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH5)) = q11EdgeS002G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 4 1 q11EdgeS002G003082P06LogH5 q11EdgeS002G003082P06LogH4 q11EdgeS002G003082P06LogH5_exact hBridge32
theorem q11EdgeS002G003082P06LogH3_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 3 3 = q11EdgeS002G003082P06LogH3 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH3 = N3.frac (8775241168174359325704870239259296775252476084639) (61423961324536651196588240600896725957798259739973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH4 = N3.frac (3275029819950503012271284) (29473892009052758740535931) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29473892009052758740535931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8774851617790950170941177228699532279685465677139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (3275029819950503012271284 : Int) * (8774851617790950170941177228699532279685465677139 : Int) = (55650054772736394813287222823499366715772500 : Int) * 297716080899522815560969 * 29473892009052758740535931 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH4) = N3.frac (55650054772736394813287222823499366715772500) (8774851617790950170941177228699532279685465677139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8774851617790950170941177228699532279685465677139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61423961324536651196588240600896725957798259739973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8774851617790950170941177228699532279685465677139 + (55650054772736394813287222823499366715772500 : Int) * 7) * (61423961324536651196588240600896725957798259739973 : Int) = (8775241168174359325704870239259296775252476084639 : Int) * 7 * 8774851617790950170941177228699532279685465677139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH4)) = N3.frac (8775241168174359325704870239259296775252476084639) (61423961324536651196588240600896725957798259739973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61423961324536651196588240600896725957798259739973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61423961324536651196588240600896725957798259739973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8775241168174359325704870239259296775252476084639 : Int) * 61423961324536651196588240600896725957798259739973 = (8775241168174359325704870239259296775252476084639 : Int) * 61423961324536651196588240600896725957798259739973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH4)) = q11EdgeS002G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 3 2 q11EdgeS002G003082P06LogH4 q11EdgeS002G003082P06LogH3 q11EdgeS002G003082P06LogH4_exact hBridge32
theorem q11EdgeS002G003082P06LogH2_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 2 4 = q11EdgeS002G003082P06LogH2 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH2 = N3.frac (18287646593376628972490631950326138287129075438114463917674087065521135712) (91434505194324571220654177905439955016523832600466390665309064760339569185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH3 = N3.frac (8775241168174359325704870239259296775252476084639) (61423961324536651196588240600896725957798259739973) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61423961324536651196588240600896725957798259739973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18286901038864914244130835581087991003304766520093278133061812952067913837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (8775241168174359325704870239259296775252476084639 : Int) * (18286901038864914244130835581087991003304766520093278133061812952067913837 : Int) = (149110902342945671959273847629456764861783604237156922454822690644375 : Int) * 297716080899522815560969 * 61423961324536651196588240600896725957798259739973 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH3) = N3.frac (149110902342945671959273847629456764861783604237156922454822690644375) (18286901038864914244130835581087991003304766520093278133061812952067913837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18286901038864914244130835581087991003304766520093278133061812952067913837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91434505194324571220654177905439955016523832600466390665309064760339569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18286901038864914244130835581087991003304766520093278133061812952067913837 + (149110902342945671959273847629456764861783604237156922454822690644375 : Int) * 5) * (91434505194324571220654177905439955016523832600466390665309064760339569185 : Int) = (18287646593376628972490631950326138287129075438114463917674087065521135712 : Int) * 5 * 18286901038864914244130835581087991003304766520093278133061812952067913837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH3)) = N3.frac (18287646593376628972490631950326138287129075438114463917674087065521135712) (91434505194324571220654177905439955016523832600466390665309064760339569185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91434505194324571220654177905439955016523832600466390665309064760339569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91434505194324571220654177905439955016523832600466390665309064760339569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18287646593376628972490631950326138287129075438114463917674087065521135712 : Int) * 91434505194324571220654177905439955016523832600466390665309064760339569185 = (18287646593376628972490631950326138287129075438114463917674087065521135712 : Int) * 91434505194324571220654177905439955016523832600466390665309064760339569185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH3)) = q11EdgeS002G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 2 3 q11EdgeS002G003082P06LogH3 q11EdgeS002G003082P06LogH2 q11EdgeS002G003082P06LogH3_exact hBridge32
theorem q11EdgeS002G003082P06LogH1_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 1 5 = q11EdgeS002G003082P06LogH1 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH1 = N3.frac (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351) (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH2 = N3.frac (18287646593376628972490631950326138287129075438114463917674087065521135712) (91434505194324571220654177905439955016523832600466390665309064760339569185) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91434505194324571220654177905439955016523832600466390665309064760339569185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (18287646593376628972490631950326138287129075438114463917674087065521135712 : Int) * (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) = (62149573624415830586701727083827806569184770311299916158748202808542349219893678890054956000 : Int) * 297716080899522815560969 * 91434505194324571220654177905439955016523832600466390665309064760339569185 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH2) = N3.frac (62149573624415830586701727083827806569184770311299916158748202808542349219893678890054956000) (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 + (62149573624415830586701727083827806569184770311299916158748202808542349219893678890054956000 : Int) * 3) * (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) = (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351 : Int) * 3 * 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH2)) = N3.frac (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351) (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351 : Int) * 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 = (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351 : Int) * 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH2)) = q11EdgeS002G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 1 4 q11EdgeS002G003082P06LogH2 q11EdgeS002G003082P06LogH1 q11EdgeS002G003082P06LogH2_exact hBridge32
theorem q11EdgeS002G003082P06LogH0_exact : hsum (q11EdgeS002G003082P06LogY ^ 2) 0 6 = q11EdgeS002G003082P06LogH0 := by
  have hBridge1 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt2 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge6 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge8 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P06LogH0 = N3.frac (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732) (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P06LogH1 = N3.frac (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351) (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053) := rfl
  have hInt19 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16992228416893455625 : Int) * (1814830319269715958718377378664156276272376941021024336026096257743741841683400238926982292365351 : Int) * (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) = (30838011322934690239155168650617870458180475423995214986125692784668876016693442772396151270054993409403233406049375 : Int) * 297716080899522815560969 * 5444304509088274628663372030811217345397423268752139108329812528622799898002541035744276712228053 := rfl
  have hBridge23 : ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH1) = N3.frac (30838011322934690239155168650617870458180475423995214986125692784668876016693442772396151270054993409403233406049375) (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 + (30838011322934690239155168650617870458180475423995214986125692784668876016693442772396151270054993409403233406049375 : Int) * 1) * (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) = (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732 : Int) * 1 * 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH1)) = N3.frac (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732) (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732 : Int) * 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 = (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732 : Int) * 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P06LogY ^ 2) * q11EdgeS002G003082P06LogH1)) = q11EdgeS002G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 0 5 q11EdgeS002G003082P06LogH1 q11EdgeS002G003082P06LogH0 q11EdgeS002G003082P06LogH1_exact hBridge32
theorem q11EdgeS002G003082P06LogP0_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P06LogP0 := by
  have hBridge1 : q11EdgeS002G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P06LogP1_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P06LogP1 := by
  have hBridge1 : q11EdgeS002G003082P06LogP1 = N3.frac (16992228416893455625) (297716080899522815560969) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16992228416893455625 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 1 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP0 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16992228416893455625 : Int) * 297716080899522815560969 = (16992228416893455625 : Int) * 297716080899522815560969 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP0 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 0 q11EdgeS002G003082P06LogP0 q11EdgeS002G003082P06LogP1 q11EdgeS002G003082P06LogP0_exact hBridge19
theorem q11EdgeS002G003082P06LogP2_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P06LogP2 := by
  have hBridge1 : q11EdgeS002G003082P06LogP2 = N3.frac (288735826571881473175918342953844140625) (88634864826171213847890679077773053330156218961) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP1 = N3.frac (16992228416893455625) (297716080899522815560969) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (88634864826171213847890679077773053330156218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16992228416893455625 : Int) * (16992228416893455625 : Int) * (88634864826171213847890679077773053330156218961 : Int) = (288735826571881473175918342953844140625 : Int) * 297716080899522815560969 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP1 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (288735826571881473175918342953844140625) (88634864826171213847890679077773053330156218961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (88634864826171213847890679077773053330156218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (88634864826171213847890679077773053330156218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288735826571881473175918342953844140625 : Int) * 88634864826171213847890679077773053330156218961 = (288735826571881473175918342953844140625 : Int) * 88634864826171213847890679077773053330156218961 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP1 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 1 q11EdgeS002G003082P06LogP1 q11EdgeS002G003082P06LogP2 q11EdgeS002G003082P06LogP1_exact hBridge19
theorem q11EdgeS002G003082P06LogP3_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P06LogP3 := by
  have hBridge1 : q11EdgeS002G003082P06LogP3 = N3.frac (4906265117249944883473453403078254640816016162814697265625) (26388024587106658360939156682666653684422462510957111303119499209333209) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP2 = N3.frac (288735826571881473175918342953844140625) (88634864826171213847890679077773053330156218961) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (88634864826171213847890679077773053330156218961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26388024587106658360939156682666653684422462510957111303119499209333209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288735826571881473175918342953844140625 : Int) * (16992228416893455625 : Int) * (26388024587106658360939156682666653684422462510957111303119499209333209 : Int) = (4906265117249944883473453403078254640816016162814697265625 : Int) * 88634864826171213847890679077773053330156218961 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP2 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (4906265117249944883473453403078254640816016162814697265625) (26388024587106658360939156682666653684422462510957111303119499209333209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26388024587106658360939156682666653684422462510957111303119499209333209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26388024587106658360939156682666653684422462510957111303119499209333209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4906265117249944883473453403078254640816016162814697265625 : Int) * 26388024587106658360939156682666653684422462510957111303119499209333209 = (4906265117249944883473453403078254640816016162814697265625 : Int) * 26388024587106658360939156682666653684422462510957111303119499209333209 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP2 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 2 q11EdgeS002G003082P06LogP2 q11EdgeS002G003082P06LogP3 q11EdgeS002G003082P06LogP2_exact hBridge19
theorem q11EdgeS002G003082P06LogP4_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P06LogP4 := by
  have hBridge1 : q11EdgeS002G003082P06LogP4 = N3.frac (83368377546147615390139671484517546860513442193714605650148332104644775390625) (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP3 = N3.frac (4906265117249944883473453403078254640816016162814697265625) (26388024587106658360939156682666653684422462510957111303119499209333209) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (26388024587106658360939156682666653684422462510957111303119499209333209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4906265117249944883473453403078254640816016162814697265625 : Int) * (16992228416893455625 : Int) * (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 : Int) = (83368377546147615390139671484517546860513442193714605650148332104644775390625 : Int) * 26388024587106658360939156682666653684422462510957111303119499209333209 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP3 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (83368377546147615390139671484517546860513442193714605650148332104644775390625) (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83368377546147615390139671484517546860513442193714605650148332104644775390625 : Int) * 7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 = (83368377546147615390139671484517546860513442193714605650148332104644775390625 : Int) * 7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP3 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 3 q11EdgeS002G003082P06LogP3 q11EdgeS002G003082P06LogP4 q11EdgeS002G003082P06LogP3_exact hBridge19
theorem q11EdgeS002G003082P06LogP5_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P06LogP5 := by
  have hBridge1 : q11EdgeS002G003082P06LogP5 = N3.frac (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625) (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP4 = N3.frac (83368377546147615390139671484517546860513442193714605650148332104644775390625) (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83368377546147615390139671484517546860513442193714605650148332104644775390625 : Int) * (16992228416893455625 : Int) * (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 : Int) = (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625 : Int) * 7856139262753643042804288644749231378639860416669753403073322552125252378070044784623775919521 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP4 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625) (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625 : Int) * 2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 = (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625 : Int) * 2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP4 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 4 q11EdgeS002G003082P06LogP4 q11EdgeS002G003082P06LogP5 q11EdgeS002G003082P06LogP4_exact hBridge19
theorem q11EdgeS002G003082P06LogP6_exact : (q11EdgeS002G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P06LogP6 := by
  have hBridge1 : q11EdgeS002G003082P06LogP6 = N3.frac (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625) (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681) := rfl
  have hBridge2 : q11EdgeS002G003082P06LogP5 = N3.frac (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625) (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849) := rfl
  have hBridge3 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hInt4 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge8 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge10 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge9.trans hBridge8
  have hInt11 : (2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1416614514009951807428699536058780822837322403447737524038771297466331847381778588199615478515625 : Int) * (16992228416893455625 : Int) * (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 : Int) = (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625 : Int) * 2338898992307881121494197249959381348937897550554875328183722907361485457269021629152796494672610181522358325412775849 * 297716080899522815560969 := rfl
  have hBridge15 : (q11EdgeS002G003082P06LogP5 * (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625) (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625 : Int) * 696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 = (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625 : Int) * 696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 := rfl
  have hBridge19 : (q11EdgeS002G003082P06LogP5 * (q11EdgeS002G003082P06LogY ^ 2)) = q11EdgeS002G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06LogY ^ 2) 5 q11EdgeS002G003082P06LogP5 q11EdgeS002G003082P06LogP6 q11EdgeS002G003082P06LogP5_exact hBridge19
def q11EdgeS002G003082P06LogPositive : QI := ⟨((745509847635 : Rat) / 1099511627776), ((745509847637 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P06LogPositive_exact : logPos q11EdgeS002G003082P06LogArgument q11EdgeS002G003082P06LogK = q11EdgeS002G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P06LogArgument q11EdgeS002G003082P06LogK q11EdgeS002G003082P06LogDown q11EdgeS002G003082P06LogUp q11EdgeS002G003082P06LogY q11EdgeS002G003082P06LogH0 q11EdgeS002G003082P06LogP6 q11EdgeS002G003082P06LogPositive
    q11EdgeS002G003082P06LogDown_exact q11EdgeS002G003082P06LogUp_exact q11EdgeS002G003082P06LogY_exact q11EdgeS002G003082P06LogH0_exact q11EdgeS002G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06LogDown = N3.frac (270755743869) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082P06LogUp = N3.frac (1083022975477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P06LogY = N3.frac (-4122163075) (545633650813) := rfl
  have hBridge7 : q11EdgeS002G003082P06LogH0 = N3.frac (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732) (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357) := rfl
  have hBridge8 : q11EdgeS002G003082P06LogP6 = N3.frac (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625) (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (270755743869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270755743868 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (545633650813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545633650812 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4122163075 : Int) * 1 < (0 : Int) * 545633650813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4122163074 rfl
  have hBridge16 : q11EdgeS002G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P06LogY) = N3.frac (4122163075) (545633650813) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4122163075) (545633650813))
  have hInt18 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4122163075 : Int) * (1620887839680684551885717849390501892684421183009952597646306100494294090763448682445660366959388910788403722744459712732 : Int) * (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) = (-6681564001448237650506227738625938157741333628351443955517934917604818349135786718434901858670942992616426964089749488648957770900 : Int) * 545633650813 * 1620857001669361617195478694221851274813963002534528602431319974801509421887431989002887970808118855794994319511053663357 := rfl
  have hBridge22 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0) = N3.frac (-6681564001448237650506227738625938157741333628351443955517934917604818349135786718434901858670942992616426964089749488648957770900) (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6681564001448237650506227738625938157741333628351443955517934917604818349135786718434901858670942992616426964089749488648957770900 : Int) * (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) = (-13363128002896475301012455477251876315482667256702887911035869835209636698271573436869803717341885985232853928179498977297915541800 : Int) * 1 * 884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) = N3.frac (-13363128002896475301012455477251876315482667256702887911035869835209636698271573436869803717341885985232853928179498977297915541800) (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (379939902380261862953766187156568501423563358680920504468544007399736528778450549741082842650489586390380581162252572855648377012333693495254430828884653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4122163075 : Int) * (24071437400743615414979340898870120531058819546024196088179993210908605754176275764185760016438145697116851806640625 : Int) * (379939902380261862953766187156568501423563358680920504468544007399736528778450549741082842650489586390380581162252572855648377012333693495254430828884653 : Int) = (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 545633650813 * 696327841609745527470754549912464255723102705960378368384641222004953718100823101590441977061825748905178863697908214915353916104974390237681 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) = N3.frac (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875) (379939902380261862953766187156568501423563358680920504468544007399736528778450549741082842650489586390380581162252572855648377012333693495254430828884653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (545633650813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4122163075 : Int) * (-4122163075 : Int) * (297716080899522815560969 : Int) = (16992228416893455625 : Int) * 545633650813 * 545633650813 := rfl
  have hBridge37 : (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) = N3.frac (16992228416893455625) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P06LogY ^ 2) = (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogY) := pow_two q11EdgeS002G003082P06LogY
  have hBridge39 : (q11EdgeS002G003082P06LogY ^ 2) = N3.frac (16992228416893455625) (297716080899522815560969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 297716080899522815560969 - (16992228416893455625 : Int) * 1) * (297716080899522815560969 : Int) = (297699088671105922105344 : Int) * 1 * 297716080899522815560969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2)) = N3.frac (297699088671105922105344) (297716080899522815560969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (379939902380261862953766187156568501423563358680920504468544007399736528778450549741082842650489586390380581162252572855648377012333693495254430828884653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297716080899522815560969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (379918217204283355845396273531989846081591965901439159524517668851559623121592581834390122545098920589568226985956856102973338007099175890864936245526528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297699088671105922105344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 297716080899522815560969 * (379918217204283355845396273531989846081591965901439159524517668851559623121592581834390122545098920589568226985956856102973338007099175890864936245526528 : Int) = (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 379939902380261862953766187156568501423563358680920504468544007399736528778450549741082842650489586390380581162252572855648377012333693495254430828884653 * (297699088671105922105344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))) = N3.frac (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875) (379918217204283355845396273531989846081591965901439159524517668851559623121592581834390122545098920589568226985956856102973338007099175890864936245526528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (379918217204283355845396273531989846081591965901439159524517668851559623121592581834390122545098920589568226985956856102973338007099175890864936245526528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * (189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 : Int) = (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 1 * 379918217204283355845396273531989846081591965901439159524517668851559623121592581834390122545098920589568226985956856102973338007099175890864936245526528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2)))) = N3.frac (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875) (189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1083022975477 : Int) * 274877906944 - (270755743869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083022975476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (270755743869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1083022975476 : Int) = (1 : Int) * 1099511627776 * (270755743869 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) / q11EdgeS002G003082P06LogDown) = N3.frac (1) (1083022975476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13363128002896475301012455477251876315482667256702887911035869835209636698271573436869803717341885985232853928179498977297915541800 : Int) * 189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 - (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241) * (4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776 : Int) = (-73670204226992896224472531361473762999494059160310887137703407014521629381671287804435496199785423731591782756481516161164859754447357017584993591612925 : Int) * 884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 * 189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) = N3.frac (-73670204226992896224472531361473762999494059160310887137703407014521629381671287804435496199785423731591782756481516161164859754447357017584993591612925) (4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-73670204226992896224472531361473762999494059160310887137703407014521629381671287804435496199785423731591782756481516161164859754447357017584993591612925 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776) * (2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000 : Int) = (1576352146404846996655722901276892766081832889504804235076977491437388455682203071312684940763540796175312779749895630483664771583213989735291716371701609000160256245471 : Int) * 4875617120788303066682585510327203024713763562401802547231310083595015163393771466874673239328769480899458912986446319988157837757772757266100015150923776 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogK : Rat) * L2.lo)) = N3.frac (1576352146404846996655722901276892766081832889504804235076977491437388455682203071312684940763540796175312779749895630483664771583213989735291716371701609000160256245471) (2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13363128002896475301012455477251876315482667256702887911035869835209636698271573436869803717341885985232853928179498977297915541800 : Int) * 189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 + (99226390415519309005628640941159720073930056585709204171255011967758141839597970996143947380572717214125220477581024169921875 : Int) * 884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241) * (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) = (-221010612680978688673417578803557165008508590614121956474513329658336173945796421040034645564602427896687814863276651875296128288058117505277258606870025 : Int) * 884394123266666614717462798205426799236260790461626013434571745945518750887456565280887831112475261188247032045412807445837791359241 * 189959108602141677922698136765994923040795982950719579762258834425779811560796290917195061272549460294784113492978428051486669003549587945432468122763264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) = N3.frac (-221010612680978688673417578803557165008508590614121956474513329658336173945796421040034645564602427896687814863276651875296128288058117505277258606870025) (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083022975476 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-221010612680978688673417578803557165008508590614121956474513329658336173945796421040034645564602427896687814863276651875296128288058117505277258606870025 : Int) * 1083022975476 + (1 : Int) * 14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328) * (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) = (-221010612667473110589133398191480596125347859618773697372789623095902956933879537012243012055262330871007983594254148400792618973215740242312595558399497 : Int) * 14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 * 1083022975476 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) / q11EdgeS002G003082P06LogDown)) = N3.frac (-221010612667473110589133398191480596125347859618773697372789623095902956933879537012243012055262330871007983594254148400792618973215740242312595558399497) (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-221010612667473110589133398191480596125347859618773697372789623095902956933879537012243012055262330871007983594254148400792618973215740242312595558399497 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328) * (6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000 : Int) = (4729056439220980951447743811050043228433287667305697539670430368902003079741172248306497606616353310616655361379306827690904601190055286776755494807602364742999336797027 : Int) * 14626851362364909200047756530981609074141290687205407641693930250785045490181314400624019717986308442698376738959338959964473513273318271798300045452771328 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) / q11EdgeS002G003082P06LogDown)) + ((q11EdgeS002G003082P06LogK : Rat) * L2.hi)) = N3.frac (4729056439220980951447743811050043228433287667305697539670430368902003079741172248306497606616353310616655361379306827690904601190055286776755494807602364742999336797027) (6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745509847635 : Int) * 2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000 ≤ (1576352146404846996655722901276892766081832889504804235076977491437388455682203071312684940763540796175312779749895630483664771583213989735291716371701609000160256245471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540085091324715475712166859227532740391784330336186379831795027356520452900771027628094812580196785027676552194817776295479850058745219080231435844495189319089437802496 rfl
  have hInt115 : (1576352146404846996655722901276892766081832889504804235076977491437388455682203071312684940763540796175312779749895630483664771583213989735291716371701609000160256245471 : Int) * 1099511627776 < ((745509847635 : Int)+1) * 2324875412363196881619732623256303322178727894974614404311804811284549314209829076230370158829102268647889572613928947443083685759436014779138572288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784790321038481405907565764028770581786943564638428024480009783928028861309058048602275346248905483620213020419111171147603835700690795698907136443504810680910562197503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogK : Rat) * L2.lo))) = N3.frac (745509847635) 1099511627776 := root129_rdn_cert (745509847635 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745509847637 : Int)-1) * 6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000 < (4729056439220980951447743811050043228433287667305697539670430368902003079741172248306497606616353310616655361379306827690904601190055286776755494807602364742999336797027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1726441567206430925666966207658171674070054103119710595157298000687534439557183774499278710194993689869191098107758386862456125484998762586836264818072702187610887421951 rfl
  have hInt119 : (4729056439220980951447743811050043228433287667305697539670430368902003079741172248306497606616353310616655361379306827690904601190055286776755494807602364742999336797027 : Int) * 1099511627776 ≤ (745509847637 : Int) * 6974626237089590644859197869768909966536183684923843212935414433853647942629487228691110476487306805943668717841786842329251057278308044337415716864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5248184669883159719192231662110738292466129581804132617778116433166113503072303454191831766292313116074477619734028455466794931793309281750579452045927297812389112578048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) / q11EdgeS002G003082P06LogDown)) + ((q11EdgeS002G003082P06LogK : Rat) * L2.hi))) = N3.frac (745509847637) 1099511627776 := root129_rup_cert (745509847637 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P06LogPositive.lo = N3.frac (745509847635) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G003082P06LogPositive.hi = N3.frac (745509847637) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745509847635 : Int) * 1099511627776 = (745509847635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogK : Rat) * L2.lo))) = q11EdgeS002G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745509847637 : Int) * 1099511627776 = (745509847637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P06LogY * q11EdgeS002G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P06LogY) * q11EdgeS002G003082P06LogP6) / ((1 : Rat) - (q11EdgeS002G003082P06LogY ^ 2))))) + ((q11EdgeS002G003082P06LogUp - q11EdgeS002G003082P06LogDown) / q11EdgeS002G003082P06LogDown)) + ((q11EdgeS002G003082P06LogK : Rat) * L2.hi))) = q11EdgeS002G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P06LogValue : QI := ⟨((745509847635 : Rat) / 1099511627776), ((745509847637 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P06LogValue_exact : logI q11EdgeS002G003082P06LogArgument = q11EdgeS002G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P06LogArgument q11EdgeS002G003082P06LogK q11EdgeS002G003082P06LogPositive q11EdgeS002G003082P06LogValue q11EdgeS002G003082P06LogK_exact q11EdgeS002G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06LogArgument = N3.frac (3103508244638335172235900615728341939476801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (3103508244638335172235900615728341939476801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3103508244638335172235900615728341939476800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P06LogPositive.lo = N3.frac (745509847635) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G003082P06LogPositive.hi = N3.frac (745509847637) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P06LogValue.lo = N3.frac (745509847635) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G003082P06LogValue.hi = N3.frac (745509847637) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745509847635 : Int) * 1099511627776 = (745509847635 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G003082P06LogPositive.lo = q11EdgeS002G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745509847637 : Int) * 1099511627776 = (745509847637 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P06LogPositive.hi = q11EdgeS002G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P06AtanMagnitude : Rat := ((584028923000748774283 : Rat) / 61192046075000000000)
def q11EdgeS002G003082P06AtanReduced : Rat := ((61192046075000000000 : Rat) / 584028923000748774283)
def q11EdgeS002G003082P06AtanRatio : Rat := ((61192046075000000000 : Rat) / 584028923000748774283)
def q11EdgeS002G003082P06AtanDown : Rat := ((115202113349 : Rat) / 1099511627776)
def q11EdgeS002G003082P06AtanUp : Rat := ((57601056675 : Rat) / 549755813888)
def q11EdgeS002G003082P06AtanIndex : Nat := 0
theorem q11EdgeS002G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P06AtanArgument = q11EdgeS002G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P06AtanArgument = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (0 : Int) * 61192046075000000000 ≤ (584028923000748774283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584028923000748774283 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P06AtanMagnitude = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (584028923000748774283 : Int) * 61192046075000000000 = (584028923000748774283 : Int) * 61192046075000000000 := rfl
  have hBridge11 : q11EdgeS002G003082P06AtanArgument = q11EdgeS002G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P06AtanMagnitude = q11EdgeS002G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P06AtanMagnitude = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt5 : (1 : Int) * 61192046075000000000 < (584028923000748774283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522836876925748774282 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (61192046075000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 61192046075000000000 * (584028923000748774283 : Int) = (61192046075000000000 : Int) * 1 * (584028923000748774283 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P06AtanMagnitude) = N3.frac (61192046075000000000) (584028923000748774283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P06AtanReduced = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hInt14 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (61192046075000000000 : Int) * 584028923000748774283 = (61192046075000000000 : Int) * 584028923000748774283 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P06AtanMagnitude) = q11EdgeS002G003082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P06AtanIndex_exact : atIdx q11EdgeS002G003082P06AtanReduced = q11EdgeS002G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P06AtanReduced = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (584028923000748774283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584028923000748774282 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (61192046075000000000 : Int) * 8 < (1 : Int) * 584028923000748774283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94492554400748774282 rfl
  have hBridge13 : q11EdgeS002G003082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P06AtanIndex]
theorem q11EdgeS002G003082P06AtanRatio_exact : (q11EdgeS002G003082P06AtanReduced - (q11EdgeS002G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P06AtanReduced * ((q11EdgeS002G003082P06AtanIndex : Rat) / 4)) = q11EdgeS002G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P06AtanReduced = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((61192046075000000000 : Int) * 1 - (0 : Int) * 584028923000748774283) * (584028923000748774283 : Int) = (61192046075000000000 : Int) * 584028923000748774283 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P06AtanReduced - ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (61192046075000000000) (584028923000748774283) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61192046075000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 584028923000748774283 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P06AtanReduced * ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P06AtanReduced * ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (61192046075000000000 : Int) * 1 * (584028923000748774283 : Int) = (61192046075000000000 : Int) * 584028923000748774283 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P06AtanReduced - ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P06AtanReduced * ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (61192046075000000000) (584028923000748774283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P06AtanRatio = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hInt35 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (584028923000748774283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (61192046075000000000 : Int) * 584028923000748774283 = (61192046075000000000 : Int) * 584028923000748774283 := rfl
  have hBridge38 : ((q11EdgeS002G003082P06AtanReduced - ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P06AtanReduced * ((q11EdgeS002G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P06AtanDown_exact : rdn q11EdgeS002G003082P06AtanRatio = q11EdgeS002G003082P06AtanDown := by
  have hBridge1 : q11EdgeS002G003082P06AtanRatio = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hInt2 : 0 < (584028923000748774283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115202113349 : Int) * 584028923000748774283 ≤ (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240588272377017796233 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 < ((115202113349 : Int)+1) * 584028923000748774283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343440650623730978049 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P06AtanRatio) = N3.frac (115202113349) 1099511627776 := root129_rdn_cert (115202113349 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115202113349 : Int) * 1099511627776 = (115202113349 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P06AtanRatio) = q11EdgeS002G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P06AtanUp_exact : rup q11EdgeS002G003082P06AtanRatio = q11EdgeS002G003082P06AtanUp := by
  have hBridge1 : q11EdgeS002G003082P06AtanRatio = N3.frac (61192046075000000000) (584028923000748774283) := rfl
  have hInt2 : 0 < (584028923000748774283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115202113350 : Int)-1) * 584028923000748774283 < (61192046075000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240588272377017796232 rfl
  have hInt4 : (61192046075000000000 : Int) * 1099511627776 ≤ (115202113350 : Int) * 584028923000748774283 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343440650623730978050 rfl
  have hBridge5 : (rup q11EdgeS002G003082P06AtanRatio) = N3.frac (115202113350) 1099511627776 := root129_rup_cert (115202113350 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P06AtanUp = N3.frac (57601056675) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115202113350 : Int) * 549755813888 = (57601056675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P06AtanRatio) = q11EdgeS002G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P06AtanH0 : Rat := ((8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G003082P06AtanH1 : Rat := ((2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G003082P06AtanH2 : Rat := ((1214905061105232358166439749066884216993998568582817151454567720292273098093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G003082P06AtanH3 : Rat := ((143464348051574124188708423249406650844137613488335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G003082P06AtanH4 : Rat := ((13178740273480238325805727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P06AtanP1 : Rat := ((13271526920075843995801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082P06AtanP2 : Rat := ((176133426790297817663992429237539062105631601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082P06AtanP3 : Rat := ((2337559515172645344826826127892642042718429378532111921364696907401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082P06AtanP4 : Rat := ((31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082P06AtanP5 : Rat := ((411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082P06AtanP6 : Rat := ((5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082P06AtanH6_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 6 0 = q11EdgeS002G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P06AtanH5_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 5 1 = q11EdgeS002G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13271526920075843995801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH6)) = q11EdgeS002G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 5 0 q11EdgeS002G003082P06AtanH6 q11EdgeS002G003082P06AtanH5 q11EdgeS002G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f1a8712784c1f8fa : q11EdgeS002G003082P06AtanH4 = N3.frac (13178740273480238325805727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanH4_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 4 2 = q11EdgeS002G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH4 = N3.frac (13178740273480238325805727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1a8712784c1f8fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13271526920075843995801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13271526920075843995801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH5) = N3.frac (-13271526920075843995801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13271526920075843995801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178740273480238325805727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH5)) = N3.frac (13178740273480238325805727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178740273480238325805727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178740273480238325805727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH5)) = q11EdgeS002G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 4 1 q11EdgeS002G003082P06AtanH5 q11EdgeS002G003082P06AtanH4 q11EdgeS002G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e87254877a985e2 : q11EdgeS002G003082P06AtanH3 = N3.frac (143464348051574124188708423249406650844137613488335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanH3_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 3 3 = q11EdgeS002G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH3 = N3.frac (143464348051574124188708423249406650844137613488335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e87254877a985e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH4 = N3.frac (13178740273480238325805727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1a8712784c1f8fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13271526920075843995801 : Int) * (13178740273480238325805727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-174902006312180673350910741357909728828529752327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH4) = N3.frac (-174902006312180673350910741357909728828529752327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-174902006312180673350910741357909728828529752327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143464348051574124188708423249406650844137613488335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH4)) = N3.frac (143464348051574124188708423249406650844137613488335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143464348051574124188708423249406650844137613488335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143464348051574124188708423249406650844137613488335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH4)) = q11EdgeS002G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 3 2 q11EdgeS002G003082P06AtanH4 q11EdgeS002G003082P06AtanH3 q11EdgeS002G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_83b3a4f83e85838c : q11EdgeS002G003082P06AtanH2 = N3.frac (1214905061105232358166439749066884216993998568582817151454567720292273098093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanH2_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 2 4 = q11EdgeS002G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH2 = N3.frac (1214905061105232358166439749066884216993998568582817151454567720292273098093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83b3a4f83e85838c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH3 = N3.frac (143464348051574124188708423249406650844137613488335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7e87254877a985e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13271526920075843995801 : Int) * (143464348051574124188708423249406650844137613488335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1903990957237596446957083789591662894889554390397357304741075440702481335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH3) = N3.frac (-1903990957237596446957083789591662894889554390397357304741075440702481335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1903990957237596446957083789591662894889554390397357304741075440702481335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214905061105232358166439749066884216993998568582817151454567720292273098093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH3)) = N3.frac (1214905061105232358166439749066884216993998568582817151454567720292273098093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214905061105232358166439749066884216993998568582817151454567720292273098093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214905061105232358166439749066884216993998568582817151454567720292273098093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH3)) = q11EdgeS002G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 2 3 q11EdgeS002G003082P06AtanH3 q11EdgeS002G003082P06AtanH2 q11EdgeS002G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1c1feefb2b248b0 : q11EdgeS002G003082P06AtanH1 = N3.frac (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanH1_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 1 5 = q11EdgeS002G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH1 = N3.frac (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1c1feefb2b248b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH2 = N3.frac (1214905061105232358166439749066884216993998568582817151454567720292273098093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83b3a4f83e85838c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13271526920075843995801 : Int) * (1214905061105232358166439749066884216993998568582817151454567720292273098093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-16123645223794479448614065861691103550746321741610170075244807851377603704553167466904510753107493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH2) = N3.frac (-16123645223794479448614065861691103550746321741610170075244807851377603704553167466904510753107493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-16123645223794479448614065861691103550746321741610170075244807851377603704553167466904510753107493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH2)) = N3.frac (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH2)) = q11EdgeS002G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 1 4 q11EdgeS002G003082P06AtanH2 q11EdgeS002G003082P06AtanH1 q11EdgeS002G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_835b674e6e30adfe : q11EdgeS002G003082P06AtanH0 = N3.frac (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanH0_exact : hsum (-q11EdgeS002G003082P06AtanDown ^ 2) 0 6 = q11EdgeS002G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge8 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (-13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P06AtanH0 = N3.frac (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_835b674e6e30adfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P06AtanH1 = N3.frac (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1c1feefb2b248b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13271526920075843995801 : Int) * (2450941381264856665717636004764141588815377401580323779213588249183286179572086667809616699658637787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32527734520984418076842196285012108592451830065690400530358961246306546384508102391091272137611326851536055242450607932387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH1) = N3.frac (-32527734520984418076842196285012108592451830065690400530358961246306546384508102391091272137611326851536055242450607932387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32527734520984418076842196285012108592451830065690400530358961246306546384508102391091272137611326851536055242450607932387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH1)) = N3.frac (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P06AtanDown ^ 2)) * q11EdgeS002G003082P06AtanH1)) = q11EdgeS002G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P06AtanDown ^ 2) 0 5 q11EdgeS002G003082P06AtanH1 q11EdgeS002G003082P06AtanH0 q11EdgeS002G003082P06AtanH1_exact hBridge33
theorem q11EdgeS002G003082P06AtanP0_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f8782e74accd23af : q11EdgeS002G003082P06AtanP1 = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP1_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP1 = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8782e74accd23af
  have hBridge2 : q11EdgeS002G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP0 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13271526920075843995801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13271526920075843995801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP0 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 0 q11EdgeS002G003082P06AtanP0 q11EdgeS002G003082P06AtanP1 q11EdgeS002G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8bf23ce1b756acb : q11EdgeS002G003082P06AtanP2 = N3.frac (176133426790297817663992429237539062105631601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP2_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP2 = N3.frac (176133426790297817663992429237539062105631601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8bf23ce1b756acb
  have hBridge2 : q11EdgeS002G003082P06AtanP1 = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8782e74accd23af
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13271526920075843995801 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (176133426790297817663992429237539062105631601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP1 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (176133426790297817663992429237539062105631601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176133426790297817663992429237539062105631601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (176133426790297817663992429237539062105631601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP1 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 1 q11EdgeS002G003082P06AtanP1 q11EdgeS002G003082P06AtanP2 q11EdgeS002G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a448a9b3dbd20796 : q11EdgeS002G003082P06AtanP3 = N3.frac (2337559515172645344826826127892642042718429378532111921364696907401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP3_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP3 = N3.frac (2337559515172645344826826127892642042718429378532111921364696907401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a448a9b3dbd20796
  have hBridge2 : q11EdgeS002G003082P06AtanP2 = N3.frac (176133426790297817663992429237539062105631601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8bf23ce1b756acb
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176133426790297817663992429237539062105631601 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2337559515172645344826826127892642042718429378532111921364696907401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP2 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (2337559515172645344826826127892642042718429378532111921364696907401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2337559515172645344826826127892642042718429378532111921364696907401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2337559515172645344826826127892642042718429378532111921364696907401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP2 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 2 q11EdgeS002G003082P06AtanP2 q11EdgeS002G003082P06AtanP3 q11EdgeS002G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7d82ec4612002ab9 : q11EdgeS002G003082P06AtanP4 = N3.frac (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP4_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP4 = N3.frac (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d82ec4612002ab9
  have hBridge2 : q11EdgeS002G003082P06AtanP3 = N3.frac (2337559515172645344826826127892642042718429378532111921364696907401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a448a9b3dbd20796
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2337559515172645344826826127892642042718429378532111921364696907401 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP3 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP3 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 3 q11EdgeS002G003082P06AtanP3 q11EdgeS002G003082P06AtanP4 q11EdgeS002G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07731eeb449ba144 : q11EdgeS002G003082P06AtanP5 = N3.frac (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP5_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP5 = N3.frac (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07731eeb449ba144
  have hBridge2 : q11EdgeS002G003082P06AtanP4 = N3.frac (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d82ec4612002ab9
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31022984032893200995535247403809669737777472109374526069255202680320764849354559129823201 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP4 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP4 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 4 q11EdgeS002G003082P06AtanP4 q11EdgeS002G003082P06AtanP5 q11EdgeS002G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0436ef8ed3052b89 : q11EdgeS002G003082P06AtanP6 = N3.frac (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanP6_exact : (q11EdgeS002G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P06AtanP6 = N3.frac (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0436ef8ed3052b89
  have hBridge2 : q11EdgeS002G003082P06AtanP5 = N3.frac (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07731eeb449ba144
  have hBridge3 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115202113349 : Int) * (115202113349 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13271526920075843995801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P06AtanDown ^ 2) = (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanDown) := pow_two q11EdgeS002G003082P06AtanDown
  have hBridge10 : (q11EdgeS002G003082P06AtanDown ^ 2) = N3.frac (13271526920075843995801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (411722367733625189567942077710706966805065098812108398456098002889866141560482428150747942492273437070516379001 : Int) * (13271526920075843995801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P06AtanP5 * (q11EdgeS002G003082P06AtanDown ^ 2)) = N3.frac (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P06AtanP5 * (q11EdgeS002G003082P06AtanDown ^ 2)) = q11EdgeS002G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P06AtanDown ^ 2) 5 q11EdgeS002G003082P06AtanP5 q11EdgeS002G003082P06AtanP6 q11EdgeS002G003082P06AtanP5_exact hBridge19
def q11EdgeS002G003082P06AtanSeries : QI := ⟨((16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Rat) / (45045 * 2 ^ 520)), ((16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082P06AtanShifted : QI := ⟨((16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Rat) / (45045 * 2 ^ 520)), ((16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G003082P06AtanPositive : QI := ⟨((4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G003082P06AtanValue : QI := ⟨((1612325518697 : Rat) / 1099511627776), ((1612325518699 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0fb2a37d291a973f : q11EdgeS002G003082P06AtanSeries.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d752c8622d5b7460 : q11EdgeS002G003082P06AtanSeries.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanSeries_exact : atser q11EdgeS002G003082P06AtanRatio = q11EdgeS002G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P06AtanRatio q11EdgeS002G003082P06AtanDown q11EdgeS002G003082P06AtanUp q11EdgeS002G003082P06AtanH0 q11EdgeS002G003082P06AtanP6 q11EdgeS002G003082P06AtanSeries
    q11EdgeS002G003082P06AtanDown_exact q11EdgeS002G003082P06AtanUp_exact q11EdgeS002G003082P06AtanH0_exact q11EdgeS002G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06AtanDown = N3.frac (115202113349) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P06AtanUp = N3.frac (57601056675) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082P06AtanH0 = N3.frac (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_835b674e6e30adfe
  have hBridge7 : q11EdgeS002G003082P06AtanP6 = N3.frac (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0436ef8ed3052b89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115202113349 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115202113349 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (115202113349 : Int) * (8914968093050153845080917734705424035959978742087569071427875709167037463903846637000629876978066259073868435643119456615453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1027023164758282202402900070950478570915770523073602569050500814725744808291180436312859020472023114764660191286871959352960704410982097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) = N3.frac (1027023164758282202402900070950478570915770523073602569050500814725744808291180436312859020472023114764660191286871959352960704410982097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115202113349 : Int) * (5464184486974172762070613300102478310131069926120461435808028282971557424730496846895582437789018423227677438248814288909853568574801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) = N3.frac (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat)) = N3.frac (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1027023164758282202402900070950478570915770523073602569050500814725744808291180436312859020472023114764660191286871959352960704410982097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) - ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat))) = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1027023164758282202402900070950478570915770523073602569050500814725744808291180436312859020472023114764660191286871959352960704410982097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (629485600628246064571567201340352659599533492675574454156139761659087204986865233533151986765544241340124150675149851775843784449946369187118549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16140732675844197601129427575386110591474268489914499364509359503499550381962756038096519032602952564106410647010864053591905080369536838113944818847591793076221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) + ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat))) = N3.frac (16140732675844197601129427575386110591474268489914499364509359503499550381962756038096519032602952564106410647010864053591905080369536838113944818847591793076221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57601056675 : Int) * 1099511627776 - (115202113349 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082P06AtanUp - q11EdgeS002G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16140732675844197601129427575386110591474268489914499364509359503499550381962756038096519032602952564106410647010864053591905080369536838113944818847591793076221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) + ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P06AtanUp - q11EdgeS002G003082P06AtanDown)) = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P06AtanSeries.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fb2a37d291a973f
  have hBridge52 : q11EdgeS002G003082P06AtanSeries.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d752c8622d5b7460
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) - ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat))) = q11EdgeS002G003082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanH0) + ((q11EdgeS002G003082P06AtanDown * q11EdgeS002G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P06AtanUp - q11EdgeS002G003082P06AtanDown)) = q11EdgeS002G003082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f110d7c0cb83adf9 : q11EdgeS002G003082P06AtanShifted.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21a413dcc2e53640 : q11EdgeS002G003082P06AtanShifted.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanShifted_exact : atanS q11EdgeS002G003082P06AtanReduced = q11EdgeS002G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P06AtanReduced q11EdgeS002G003082P06AtanRatio q11EdgeS002G003082P06AtanIndex q11EdgeS002G003082P06AtanSeries q11EdgeS002G003082P06AtanShifted
    q11EdgeS002G003082P06AtanIndex_exact q11EdgeS002G003082P06AtanRatio_exact q11EdgeS002G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06AtanSeries.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fb2a37d291a973f
  have hBridge5 : q11EdgeS002G003082P06AtanSeries.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d752c8622d5b7460
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P06AtanSeries.lo) = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P06AtanSeries.hi) = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P06AtanShifted.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f110d7c0cb83adf9
  have hBridge17 : q11EdgeS002G003082P06AtanShifted.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a413dcc2e53640
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P06AtanSeries.lo) = q11EdgeS002G003082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P06AtanSeries.hi) = q11EdgeS002G003082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_66cc3db3ee2e0a6c : q11EdgeS002G003082P06AtanPositive.lo = N3.frac (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed5c6478e99d59b7 : q11EdgeS002G003082P06AtanPositive.hi = N3.frac (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P06AtanPositive_exact : atanP q11EdgeS002G003082P06AtanMagnitude = q11EdgeS002G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P06AtanMagnitude q11EdgeS002G003082P06AtanReduced q11EdgeS002G003082P06AtanShifted q11EdgeS002G003082P06AtanPositive
    q11EdgeS002G003082P06AtanReduced_exact q11EdgeS002G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06AtanMagnitude = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (1 : Int) * 61192046075000000000 < (584028923000748774283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522836876925748774282 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P06AtanShifted.lo = N3.frac (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f110d7c0cb83adf9
  have hBridge24 : q11EdgeS002G003082P06AtanShifted.hi = N3.frac (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a413dcc2e53640
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16140732675984816764578411445448694638690301666156944967845703128990001107209080908071655374961271752518905642851758457704268841697862292178418359659213634054141 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P06AtanShifted.hi) = N3.frac (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (16140732675839835265917073830158629630768979845983474597405117772532248333414458563765960056534567820838125425418376993227726291896730240687706690509125061531651 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P06AtanShifted.lo) = N3.frac (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P06AtanPositive.lo = N3.frac (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66cc3db3ee2e0a6c
  have hBridge46 : q11EdgeS002G003082P06AtanPositive.hi = N3.frac (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed5c6478e99d59b7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P06AtanShifted.hi) = q11EdgeS002G003082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P06AtanShifted.lo) = q11EdgeS002G003082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P06AtanValue_exact : atanI q11EdgeS002G003082P06AtanArgument = q11EdgeS002G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P06AtanArgument q11EdgeS002G003082P06AtanMagnitude q11EdgeS002G003082P06AtanPositive q11EdgeS002G003082P06AtanValue
    q11EdgeS002G003082P06AtanMagnitude_exact q11EdgeS002G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06AtanArgument = N3.frac (584028923000748774283) (61192046075000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (61192046075000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61192046074999999999 rfl
  have hInt7 : (0 : Int) * 61192046075000000000 ≤ (584028923000748774283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584028923000748774283 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P06AtanPositive.lo = N3.frac (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66cc3db3ee2e0a6c
  have hBridge10 : q11EdgeS002G003082P06AtanPositive.hi = N3.frac (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed5c6478e99d59b7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1612325518697 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335161120263667326731287216637459662751264365005246093382529692664575696320915558697174347160810050066490350118923165674075434038139926386658843874713810880112748749737951232 rfl
  have hInt13 : (4324414551670782537915324098088782994938699107300908913722833428969205111378759313445769510787816983074303259890050689802908635265372812739516717689576488545376728666888186807 : Int) * 1099511627776 < ((1612325518697 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2613836478389966883963595381234524413480708454274950975462967500853231240860055747797163679015597005110743463611595702298128392384048224215084826630555027519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P06AtanPositive.lo) = N3.frac (1612325518697) 1099511627776 := root129_rdn_cert (1612325518697 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1612325518699 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 426645936628533891860171218783691131020833115450034174710710728878049926657737642202600047788213956841745679112960905266264345760434667156959932155605542585878453218101428223 rfl
  have hInt17 : (4324414551673547840562617182076811011876903321853025761030426576994625123933119824474120861575305395432595495549981291219475929017427126201133559368648042025025957578496562249 : Int) * 1099511627776 ≤ (1612325518699 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2522351662025100318834711379088292945211139703830162894134786464639757010523233664291737978388193098335488134617557962705939480661753483444783738349663295814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G003082P06AtanPositive.hi) = N3.frac (1612325518699) 1099511627776 := root129_rup_cert (1612325518699 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P06AtanValue.lo = N3.frac (1612325518697) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P06AtanValue.hi = N3.frac (1612325518699) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612325518697 : Int) * 1099511627776 = (1612325518697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P06AtanPositive.lo) = q11EdgeS002G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612325518699 : Int) * 1099511627776 = (1612325518699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P06AtanPositive.hi) = q11EdgeS002G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P06 : EV := ⟨⟨((-389341228301 : Rat) / 549755813888), ((-778682456599 : Rat) / 1099511627776)⟩, ⟨((745509847635 : Rat) / 2199023255552), ((745509847637 : Rat) / 2199023255552)⟩, ⟨((1612325518697 : Rat) / 1099511627776), ((1612325518699 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P06AtU_exact : edge q11EdgeS002G003082P06U q11EdgeS002G003082Y = q11EdgeS002G003082P06 := by
  refine q11Edge082_exact q11EdgeS002G003082P06U q11EdgeS002G003082Y q11EdgeS002G003082P06LogArgument q11EdgeS002G003082P06AtanArgument q11EdgeS002G003082P06LogValue q11EdgeS002G003082P06AtanValue q11EdgeS002G003082P06
    q11EdgeS002G003082P06LogArgument_exact q11EdgeS002G003082P06AtanArgument_exact q11EdgeS002G003082P06LogValue_exact q11EdgeS002G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P06U = N3.frac (1752086769002246322849) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (1752086769002246322849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752086769002246322849 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P06LogValue.lo = N3.frac (745509847635) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G003082P06LogValue.hi = N3.frac (745509847637) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (745509847635 : Int) * (2199023255552 : Int) = (745509847635 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) = N3.frac (745509847635) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745509847637 : Int) * (2199023255552 : Int) = (745509847637 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) = N3.frac (745509847637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P06AtanValue.lo = N3.frac (1612325518697) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P06AtanValue.hi = N3.frac (1612325518699) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((745509847635 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453513407917 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1453513407917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1752086769002246322849 : Int) * (-1453513407917 : Int) * (2760084348938792638086916341760000 : Int) = (-2546681610578740610552531814595533 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2546681610578740610552531814595533) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1612325518697 : Int) * (4312631795216863497010806784 : Int) = (924951538387547793415078125 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.lo) = N3.frac (924951538387547793415078125) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2546681610578740610552531814595533 : Int) * 4312631795216863497010806784 + (924951538387547793415078125 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-1954712626010710022766881814595533 : Int) * 2760084348938792638086916341760000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.lo)) = N3.frac (-1954712626010710022766881814595533) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745509847637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453513407915 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1453513407915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1752086769002246322849 : Int) * (-1453513407915 : Int) * (552016869787758527617383268352000 : Int) = (-509336322115047287402905464389967 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-509336322115047287402905464389967) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1612325518699 : Int) * (4312631795216863497010806784 : Int) = (924951538388695144278984375 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.hi) = N3.frac (924951538388695144278984375) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (552016869787758527617383268352000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509336322115047287402905464389967 : Int) * 4312631795216863497010806784 + (924951538388695144278984375 : Int) * 552016869787758527617383268352000) * (552016869787758527617383268352000 : Int) = (-390942525201294308935195464389967 : Int) * 552016869787758527617383268352000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.hi)) = N3.frac (-390942525201294308935195464389967) (552016869787758527617383268352000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-778682456602 : Int) * 2760084348938792638086916341760000 ≤ (-1954712626010710022766881814595533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1055528819460083246788676411195392 rfl
  have hInt80 : (-1954712626010710022766881814595533 : Int) * 1099511627776 < ((-778682456602 : Int)+1) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1704555529478709391298239930564607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.lo))) = N3.frac (-778682456602) 1099511627776 := root129_rdn_cert (-778682456602 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (552016869787758527617383268352000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-778682456599 : Int)-1) * 552016869787758527617383268352000 < (-390942525201294308935195464389967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39123213321161915927534510276607 rfl
  have hInt84 : (-390942525201294308935195464389967 : Int) * 1099511627776 ≤ (-778682456599 : Int) * 552016869787758527617383268352000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 512893656466596611689848758075392 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.hi))) = N3.frac (-778682456599) 1099511627776 := root129_rup_cert (-778682456599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P06.g.lo = N3.frac (-389341228301) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-778682456602 : Int) * 549755813888 = (-389341228301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.lo))) = q11EdgeS002G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P06.g.hi = N3.frac (-778682456599) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-778682456599 : Int) * 1099511627776 = (-778682456599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P06AtanValue.hi))) = q11EdgeS002G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P06.l.lo = N3.frac (745509847635) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745509847635 : Int) * 2199023255552 = (745509847635 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.lo) = q11EdgeS002G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P06.l.hi = N3.frac (745509847637) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745509847637 : Int) * 2199023255552 = (745509847637 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P06LogValue.hi) = q11EdgeS002G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P06.a.lo = N3.frac (1612325518697) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1612325518697 : Int) * 1099511627776 = (1612325518697 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P06AtanValue.lo = q11EdgeS002G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P06.a.hi = N3.frac (1612325518699) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612325518699 : Int) * 1099511627776 = (1612325518699 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P06AtanValue.hi = q11EdgeS002G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P06_exact : edge (q11EdgeS002G003082X - pinnedEdge 6) q11EdgeS002G003082Y = q11EdgeS002G003082P06 := by
  rw [q11EdgeS002G003082P06U_exact]
  exact q11EdgeS002G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
