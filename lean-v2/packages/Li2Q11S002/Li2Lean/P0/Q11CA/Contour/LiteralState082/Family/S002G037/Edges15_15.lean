/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082E2U : Rat := ((1944206890558289334449 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082E2LogArgument : Rat := ((4850528855820782839712707288179507378133601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082E2AtanArgument : Rat := ((1944206890558289334449 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082E2U_exact : q11EdgeS002G037082X - 2 = q11EdgeS002G037082E2U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 1 - (2 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (1944206890558289334449 : Int) * 5040830206232774005000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082X - (2 : Rat)) = N3.frac (1944206890558289334449) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082E2U = N3.frac (1944206890558289334449) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1944206890558289334449 : Int) * 5040830206232774005000 = (1944206890558289334449 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X - (2 : Rat)) = q11EdgeS002G037082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082E2LogArgument_exact : q11EdgeS002G037082E2U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082E2LogArgument := by
  have hBridge1 : q11EdgeS002G037082E2U = N3.frac (1944206890558289334449) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1944206890558289334449 : Int) * (1944206890558289334449 : Int) * (25409969168068750907205373797403740025000000 : Int) = (3779940433294332041610207288179507378133601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082E2U * q11EdgeS002G037082E2U) = N3.frac (3779940433294332041610207288179507378133601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2U ^ 2) = (q11EdgeS002G037082E2U * q11EdgeS002G037082E2U) := pow_two q11EdgeS002G037082E2U
  have hBridge8 : (q11EdgeS002G037082E2U ^ 2) = N3.frac (3779940433294332041610207288179507378133601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3779940433294332041610207288179507378133601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082E2U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082E2LogArgument = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 = (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082E2U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082E2AtanArgument_exact : q11EdgeS002G037082E2U / q11EdgeS002G037082Y = q11EdgeS002G037082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G037082E2U = N3.frac (1944206890558289334449) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1944206890558289334449 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (1944206890558289334449 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082E2U / q11EdgeS002G037082Y) = N3.frac (1944206890558289334449) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082E2AtanArgument = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1944206890558289334449 : Int) * 1034692428950000000000 = (1944206890558289334449 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082E2U / q11EdgeS002G037082Y) = q11EdgeS002G037082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082E2LogK : Int := -2
def q11EdgeS002G037082E2LogDown : Rat := ((839546532711 : Rat) / 1099511627776)
def q11EdgeS002G037082E2LogUp : Rat := ((104943316589 : Rat) / 137438953472)
def q11EdgeS002G037082E2LogY : Rat := ((-259965095065 : Rat) / 1939058160487)
theorem q11EdgeS002G037082E2LogK_exact : logRed q11EdgeS002G037082E2LogArgument = q11EdgeS002G037082E2LogK := by
  have hBridge1 : q11EdgeS002G037082E2LogArgument = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9574621253282971760053954637808470760173599 : Int) * 4850528855820782839712707288179507378133601 + (1827706927364751311467361022623627094177735 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082E2LogArgument.num = (4850528855820782839712707288179507378133601 : Int) ∧ q11EdgeS002G037082E2LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (-9574621253282971760053954637808470760173599) (1827706927364751311467361022623627094177735) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4850528855820782839712707288179507378133601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4850528855820782839712707288179507378133601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4850528855820782839712707288179507378133601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3176246146008593863400671724675467503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4850528855820782839712707288179507378133601 : Int) * 8 * (3176246146008593863400671724675467503125000 : Int) = (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G037082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4850528855820782839712707288179507378133601) (3176246146008593863400671724675467503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3176246146008593863400671724675467503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3176246146008593863400671724675467503124999 rfl
  have hInt42 : (4 : Int) * 3176246146008593863400671724675467503125000 < (4850528855820782839712707288179507378133601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1846601983427973065535434965836652121900802 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G037082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4850528855820782839712707288179507378133601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G037082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G037082E2LogDown_exact : rdn (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK) = q11EdgeS002G037082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G037082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G037082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G037082E2LogArgument = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := rfl
  have hInt11 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4850528855820782839712707288179507378133601 : Int) * 4 * (6352492292017187726801343449350935006250000 : Int) = (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK) = N3.frac (4850528855820782839712707288179507378133601) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6352492292017187726801343449350935006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (839546532711 : Int) * 6352492292017187726801343449350935006250000 ≤ (4850528855820782839712707288179507378133601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1584492569874667018818553074376969866751376 rfl
  have hInt19 : (4850528855820782839712707288179507378133601 : Int) * 1099511627776 < ((839546532711 : Int)+1) * 6352492292017187726801343449350935006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4767999722142520707982790374973965139498623 rfl
  have hBridge20 : (rdn (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK)) = N3.frac (839546532711) 1099511627776 := root129_rdn_cert (839546532711 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G037082E2LogDown = N3.frac (839546532711) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (839546532711 : Int) * 1099511627776 = (839546532711 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK)) = q11EdgeS002G037082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G037082E2LogUp_exact : rup (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK) = q11EdgeS002G037082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G037082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G037082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G037082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G037082E2LogArgument = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := rfl
  have hInt18 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6352492292017187726801343449350935006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4850528855820782839712707288179507378133601 : Int) * 4 * (6352492292017187726801343449350935006250000 : Int) = (4850528855820782839712707288179507378133601 : Int) * 25409969168068750907205373797403740025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK) = N3.frac (4850528855820782839712707288179507378133601) (6352492292017187726801343449350935006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6352492292017187726801343449350935006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((839546532712 : Int)-1) * 6352492292017187726801343449350935006250000 < (4850528855820782839712707288179507378133601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1584492569874667018818553074376969866751375 rfl
  have hInt26 : (4850528855820782839712707288179507378133601 : Int) * 1099511627776 ≤ (839546532712 : Int) * 6352492292017187726801343449350935006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4767999722142520707982790374973965139498624 rfl
  have hBridge27 : (rup (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK)) = N3.frac (839546532712) 1099511627776 := root129_rup_cert (839546532712 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G037082E2LogUp = N3.frac (104943316589) (137438953472) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (839546532712 : Int) * 137438953472 = (104943316589 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G037082E2LogArgument / pow2z q11EdgeS002G037082E2LogK)) = q11EdgeS002G037082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G037082E2LogY_exact : logCoordinate q11EdgeS002G037082E2LogDown = q11EdgeS002G037082E2LogY := by
  have hBridge1 : q11EdgeS002G037082E2LogDown = N3.frac (839546532711) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((839546532711 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259965095065 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082E2LogDown - (1 : Rat)) = N3.frac (-259965095065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((839546532711 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1939058160487 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082E2LogDown + (1 : Rat)) = N3.frac (1939058160487) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-259965095065 : Int) * 1099511627776 * (1939058160487 : Int) = (-259965095065 : Int) * 1099511627776 * (1939058160487 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082E2LogDown - (1 : Rat)) / (q11EdgeS002G037082E2LogDown + (1 : Rat))) = N3.frac (-259965095065) (1939058160487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082E2LogDown = ((q11EdgeS002G037082E2LogDown - (1 : Rat)) / (q11EdgeS002G037082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082E2LogDown = N3.frac (-259965095065) (1939058160487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt23 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-259965095065 : Int) * 1939058160487 = (-259965095065 : Int) * 1939058160487 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082E2LogDown = q11EdgeS002G037082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082E2LogH0 : Rat := ((74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476 : Rat) / 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051)
def q11EdgeS002G037082E2LogH1 : Rat := ((6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313 : Rat) / 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379)
def q11EdgeS002G037082E2LogH2 : Rat := ((5330875894250409083503823013607701038143128085488015564489893468176116877216 : Rat) / 26311778983469875952486342300096296804250967022138569864652881427179761815455)
def q11EdgeS002G037082E2LogH3 : Rat := ((202776623887110125023095870035132230735034180577977 : Rat) / 1399582607641630386410945402703676802365232126401539)
def q11EdgeS002G037082E2LogH4 : Rat := ((41967648703132901115036884 : Rat) / 372234708425371596559639731)
def q11EdgeS002G037082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082E2LogP1 : Rat := ((67581850652154487354225 : Rat) / 3759946549751228248077169)
def q11EdgeS002G037082E2LogP2 : Rat := ((4567306537570113907705737008752015440625350625 : Rat) / 14137198056986165519302478815188654569345779054561)
def q11EdgeS002G037082E2LogP3 : Rat := ((308667028304672256192120982947101259562676183958443415497519200140625 : Rat) / 53155109057514900914113822828477367281315084893209232049803800862989417809)
def q11EdgeS002G037082E2LogP4 : Rat := ((20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625 : Rat) / 199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721)
def q11EdgeS002G037082E2LogP5 : Rat := ((1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625 : Rat) / 751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849)
def q11EdgeS002G037082E2LogP6 : Rat := ((95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625 : Rat) / 2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481)
theorem q11EdgeS002G037082E2LogH6_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 6 0 = q11EdgeS002G037082E2LogH6 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082E2LogH5_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 5 1 = q11EdgeS002G037082E2LogH5 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3759946549751228248077169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH6)) = q11EdgeS002G037082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 5 0 q11EdgeS002G037082E2LogH6 q11EdgeS002G037082E2LogH5 q11EdgeS002G037082E2LogH6_exact hBridge32
theorem q11EdgeS002G037082E2LogH4_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 4 2 = q11EdgeS002G037082E2LogH4 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH4 = N3.frac (41967648703132901115036884) (372234708425371596559639731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41359412047263510728848859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (1 : Int) * (41359412047263510728848859 : Int) = (67581850652154487354225 : Int) * 3759946549751228248077169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH5) = N3.frac (67581850652154487354225) (41359412047263510728848859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41359412047263510728848859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (372234708425371596559639731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41359412047263510728848859 + (67581850652154487354225 : Int) * 9) * (372234708425371596559639731 : Int) = (41967648703132901115036884 : Int) * 9 * 41359412047263510728848859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH5)) = N3.frac (41967648703132901115036884) (372234708425371596559639731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (372234708425371596559639731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372234708425371596559639731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41967648703132901115036884 : Int) * 372234708425371596559639731 = (41967648703132901115036884 : Int) * 372234708425371596559639731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH5)) = q11EdgeS002G037082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 4 1 q11EdgeS002G037082E2LogH5 q11EdgeS002G037082E2LogH4 q11EdgeS002G037082E2LogH5_exact hBridge32
theorem q11EdgeS002G037082E2LogH3_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 3 3 = q11EdgeS002G037082E2LogH3 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH3 = N3.frac (202776623887110125023095870035132230735034180577977) (1399582607641630386410945402703676802365232126401539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH4 = N3.frac (41967648703132901115036884) (372234708425371596559639731) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (372234708425371596559639731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (41967648703132901115036884 : Int) * (1399582607641630386410945402703676802365232126401539 : Int) = (2836251366877212678675098220321258968572448234900 : Int) * 3759946549751228248077169 * 372234708425371596559639731 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH4) = N3.frac (2836251366877212678675098220321258968572448234900) (1399582607641630386410945402703676802365232126401539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1399582607641630386410945402703676802365232126401539 + (2836251366877212678675098220321258968572448234900 : Int) * 7) * (1399582607641630386410945402703676802365232126401539 : Int) = (202776623887110125023095870035132230735034180577977 : Int) * 7 * 1399582607641630386410945402703676802365232126401539 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH4)) = N3.frac (202776623887110125023095870035132230735034180577977) (1399582607641630386410945402703676802365232126401539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (202776623887110125023095870035132230735034180577977 : Int) * 1399582607641630386410945402703676802365232126401539 = (202776623887110125023095870035132230735034180577977 : Int) * 1399582607641630386410945402703676802365232126401539 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH4)) = q11EdgeS002G037082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 3 2 q11EdgeS002G037082E2LogH4 q11EdgeS002G037082E2LogH3 q11EdgeS002G037082E2LogH4_exact hBridge32
theorem q11EdgeS002G037082E2LogH2_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 2 4 = q11EdgeS002G037082E2LogH2 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH2 = N3.frac (5330875894250409083503823013607701038143128085488015564489893468176116877216) (26311778983469875952486342300096296804250967022138569864652881427179761815455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH3 = N3.frac (202776623887110125023095870035132230735034180577977) (1399582607641630386410945402703676802365232126401539) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1399582607641630386410945402703676802365232126401539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5262355796693975190497268460019259360850193404427713972930576285435952363091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (202776623887110125023095870035132230735034180577977 : Int) * (5262355796693975190497268460019259360850193404427713972930576285435952363091 : Int) = (13704019511286778601310910717688335458586936212060318311863436548032902825 : Int) * 3759946549751228248077169 * 1399582607641630386410945402703676802365232126401539 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH3) = N3.frac (13704019511286778601310910717688335458586936212060318311863436548032902825) (5262355796693975190497268460019259360850193404427713972930576285435952363091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5262355796693975190497268460019259360850193404427713972930576285435952363091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26311778983469875952486342300096296804250967022138569864652881427179761815455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5262355796693975190497268460019259360850193404427713972930576285435952363091 + (13704019511286778601310910717688335458586936212060318311863436548032902825 : Int) * 5) * (26311778983469875952486342300096296804250967022138569864652881427179761815455 : Int) = (5330875894250409083503823013607701038143128085488015564489893468176116877216 : Int) * 5 * 5262355796693975190497268460019259360850193404427713972930576285435952363091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH3)) = N3.frac (5330875894250409083503823013607701038143128085488015564489893468176116877216) (26311778983469875952486342300096296804250967022138569864652881427179761815455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26311778983469875952486342300096296804250967022138569864652881427179761815455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26311778983469875952486342300096296804250967022138569864652881427179761815455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5330875894250409083503823013607701038143128085488015564489893468176116877216 : Int) * 26311778983469875952486342300096296804250967022138569864652881427179761815455 = (5330875894250409083503823013607701038143128085488015564489893468176116877216 : Int) * 26311778983469875952486342300096296804250967022138569864652881427179761815455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH3)) = q11EdgeS002G037082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 2 3 q11EdgeS002G037082E2LogH3 q11EdgeS002G037082E2LogH2 q11EdgeS002G037082E2LogH3_exact hBridge32
theorem q11EdgeS002G037082E2LogH1_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 1 5 = q11EdgeS002G037082E2LogH1 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH1 = N3.frac (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313) (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH2 = N3.frac (5330875894250409083503823013607701038143128085488015564489893468176116877216) (26311778983469875952486342300096296804250967022138569864652881427179761815455) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26311778983469875952486342300096296804250967022138569864652881427179761815455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (5330875894250409083503823013607701038143128085488015564489893468176116877216 : Int) * (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) = (72054091706080329016772828073122125597379831515805054815999957614434461826591794215505493804767520 : Int) * 3759946549751228248077169 * 26311778983469875952486342300096296804250967022138569864652881427179761815455 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH2) = N3.frac (72054091706080329016772828073122125597379831515805054815999957614434461826591794215505493804767520) (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 + (72054091706080329016772828073122125597379831515805054815999957614434461826591794215505493804767520 : Int) * 3) * (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) = (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313 : Int) * 3 * 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH2)) = N3.frac (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313) (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313 : Int) * 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 = (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313 : Int) * 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH2)) = q11EdgeS002G037082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 1 4 q11EdgeS002G037082E2LogH2 q11EdgeS002G037082E2LogH1 q11EdgeS002G037082E2LogH2_exact hBridge32
theorem q11EdgeS002G037082E2LogH0_exact : hsum (q11EdgeS002G037082E2LogY ^ 2) 0 6 = q11EdgeS002G037082E2LogH0 := by
  have hBridge1 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt2 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge6 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge8 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082E2LogH0 = N3.frac (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476) (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082E2LogH1 = N3.frac (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313) (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379) := rfl
  have hInt19 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (67581850652154487354225 : Int) * (6667446265487042979853763511127710563212726619069425481404745059735163313909217952304211761296557313 : Int) * (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) = (450598357745410516838574540610136543283968262026647126854966948765369641754081286898304616745816160126251250470886445197425 : Int) * 3759946549751228248077169 * 19786176521342887952510972049163765312846040362660861279766235306362186556247878474266118802475369379 := rfl
  have hBridge23 : ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH1) = N3.frac (450598357745410516838574540610136543283968262026647126854966948765369641754081286898304616745816160126251250470886445197425) (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 + (450598357745410516838574540610136543283968262026647126854966948765369641754081286898304616745816160126251250470886445197425 : Int) * 1) * (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) = (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476 : Int) * 1 * 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH1)) = N3.frac (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476) (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476 : Int) * 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 = (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476 : Int) * 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082E2LogY ^ 2) * q11EdgeS002G037082E2LogH1)) = q11EdgeS002G037082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 0 5 q11EdgeS002G037082E2LogH1 q11EdgeS002G037082E2LogH0 q11EdgeS002G037082E2LogH1_exact hBridge32
theorem q11EdgeS002G037082E2LogP0_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082E2LogP0 := by
  have hBridge1 : q11EdgeS002G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082E2LogP1_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082E2LogP1 := by
  have hBridge1 : q11EdgeS002G037082E2LogP1 = N3.frac (67581850652154487354225) (3759946549751228248077169) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (67581850652154487354225 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP0 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67581850652154487354225 : Int) * 3759946549751228248077169 = (67581850652154487354225 : Int) * 3759946549751228248077169 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP0 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 0 q11EdgeS002G037082E2LogP0 q11EdgeS002G037082E2LogP1 q11EdgeS002G037082E2LogP0_exact hBridge19
theorem q11EdgeS002G037082E2LogP2_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082E2LogP2 := by
  have hBridge1 : q11EdgeS002G037082E2LogP2 = N3.frac (4567306537570113907705737008752015440625350625) (14137198056986165519302478815188654569345779054561) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP1 = N3.frac (67581850652154487354225) (3759946549751228248077169) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14137198056986165519302478815188654569345779054561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67581850652154487354225 : Int) * (67581850652154487354225 : Int) * (14137198056986165519302478815188654569345779054561 : Int) = (4567306537570113907705737008752015440625350625 : Int) * 3759946549751228248077169 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP1 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (4567306537570113907705737008752015440625350625) (14137198056986165519302478815188654569345779054561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14137198056986165519302478815188654569345779054561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14137198056986165519302478815188654569345779054561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4567306537570113907705737008752015440625350625 : Int) * 14137198056986165519302478815188654569345779054561 = (4567306537570113907705737008752015440625350625 : Int) * 14137198056986165519302478815188654569345779054561 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP1 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 1 q11EdgeS002G037082E2LogP1 q11EdgeS002G037082E2LogP2 q11EdgeS002G037082E2LogP1_exact hBridge19
theorem q11EdgeS002G037082E2LogP3_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082E2LogP3 := by
  have hBridge1 : q11EdgeS002G037082E2LogP3 = N3.frac (308667028304672256192120982947101259562676183958443415497519200140625) (53155109057514900914113822828477367281315084893209232049803800862989417809) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP2 = N3.frac (4567306537570113907705737008752015440625350625) (14137198056986165519302478815188654569345779054561) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (14137198056986165519302478815188654569345779054561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53155109057514900914113822828477367281315084893209232049803800862989417809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4567306537570113907705737008752015440625350625 : Int) * (67581850652154487354225 : Int) * (53155109057514900914113822828477367281315084893209232049803800862989417809 : Int) = (308667028304672256192120982947101259562676183958443415497519200140625 : Int) * 14137198056986165519302478815188654569345779054561 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP2 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (308667028304672256192120982947101259562676183958443415497519200140625) (53155109057514900914113822828477367281315084893209232049803800862989417809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53155109057514900914113822828477367281315084893209232049803800862989417809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53155109057514900914113822828477367281315084893209232049803800862989417809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308667028304672256192120982947101259562676183958443415497519200140625 : Int) * 53155109057514900914113822828477367281315084893209232049803800862989417809 = (308667028304672256192120982947101259562676183958443415497519200140625 : Int) * 53155109057514900914113822828477367281315084893209232049803800862989417809 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP2 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 2 q11EdgeS002G037082E2LogP2 q11EdgeS002G037082E2LogP3 q11EdgeS002G037082E2LogP2_exact hBridge19
theorem q11EdgeS002G037082E2LogP4_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082E2LogP4 := by
  have hBridge1 : q11EdgeS002G037082E2LogP4 = N3.frac (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625) (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP3 = N3.frac (308667028304672256192120982947101259562676183958443415497519200140625) (53155109057514900914113822828477367281315084893209232049803800862989417809) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (53155109057514900914113822828477367281315084893209232049803800862989417809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (308667028304672256192120982947101259562676183958443415497519200140625 : Int) * (67581850652154487354225 : Int) * (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 : Int) = (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625 : Int) * 53155109057514900914113822828477367281315084893209232049803800862989417809 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP3 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625) (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625 : Int) * 199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 = (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625 : Int) * 199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP3 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 3 q11EdgeS002G037082E2LogP3 q11EdgeS002G037082E2LogP4 q11EdgeS002G037082E2LogP3_exact hBridge19
theorem q11EdgeS002G037082E2LogP5_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082E2LogP5 := by
  have hBridge1 : q11EdgeS002G037082E2LogP5 = N3.frac (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625) (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP4 = N3.frac (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625) (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20860289008130702324323084492711318284032472714439803904766284171015800251218363404187890625 : Int) * (67581850652154487354225 : Int) * (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 : Int) = (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625 : Int) * 199860368902453413661726990395593589018646872350109709896628639458203904608564429032991099014902721 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP4 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625) (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625 : Int) * 751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 = (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625 : Int) * 751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP4 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 4 q11EdgeS002G037082E2LogP4 q11EdgeS002G037082E2LogP5 q11EdgeS002G037082E2LogP4_exact hBridge19
theorem q11EdgeS002G037082E2LogP6_exact : (q11EdgeS002G037082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082E2LogP6 := by
  have hBridge1 : q11EdgeS002G037082E2LogP6 = N3.frac (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625) (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481) := rfl
  have hBridge2 : q11EdgeS002G037082E2LogP5 = N3.frac (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625) (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849) := rfl
  have hBridge3 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hInt4 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge8 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge10 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge9.trans hBridge8
  have hInt11 : (751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1409776936308268989035506924897469226008889585163947915109719757068856606818668245033170150860708489007439931640625 : Int) * (67581850652154487354225 : Int) * (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 : Int) = (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625 : Int) * 751464304486787385121326636572620118965242013262786214414452520131257211001120144750951408821113331331266616107143836076849 * 3759946549751228248077169 := rfl
  have hBridge15 : (q11EdgeS002G037082E2LogP5 * (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625) (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625 : Int) * 2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 = (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625 : Int) * 2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 := rfl
  have hBridge19 : (q11EdgeS002G037082E2LogP5 * (q11EdgeS002G037082E2LogY ^ 2)) = q11EdgeS002G037082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2LogY ^ 2) 5 q11EdgeS002G037082E2LogP5 q11EdgeS002G037082E2LogP6 q11EdgeS002G037082E2LogP5_exact hBridge19
def q11EdgeS002G037082E2LogPositive : QI := ⟨((-1820850456075 : Rat) / 1099511627776), ((-455212614013 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082E2LogPositive_exact : logPos q11EdgeS002G037082E2LogArgument q11EdgeS002G037082E2LogK = q11EdgeS002G037082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082E2LogArgument q11EdgeS002G037082E2LogK q11EdgeS002G037082E2LogDown q11EdgeS002G037082E2LogUp q11EdgeS002G037082E2LogY q11EdgeS002G037082E2LogH0 q11EdgeS002G037082E2LogP6 q11EdgeS002G037082E2LogPositive
    q11EdgeS002G037082E2LogDown_exact q11EdgeS002G037082E2LogUp_exact q11EdgeS002G037082E2LogY_exact q11EdgeS002G037082E2LogH0_exact q11EdgeS002G037082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2LogDown = N3.frac (839546532711) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082E2LogUp = N3.frac (104943316589) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G037082E2LogY = N3.frac (-259965095065) (1939058160487) := rfl
  have hBridge7 : q11EdgeS002G037082E2LogH0 = N3.frac (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476) (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051) := rfl
  have hBridge8 : q11EdgeS002G037082E2LogP6 = N3.frac (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625) (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (839546532711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839546532710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1939058160487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939058160486 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-259965095065 : Int) * 1 < (0 : Int) * 1939058160487 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965095064 rfl
  have hBridge16 : q11EdgeS002G037082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082E2LogY) = N3.frac (259965095065) (1939058160487) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-259965095065) (1939058160487))
  have hInt18 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-259965095065 : Int) * (74845564501937361643849911561299528320842927575042482353885766441759833530864975617242494090036035961921646245078126216805476 : Int) * (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) = (-19457234290939735596418726931625074454867591487978828846541498245182481909749887998015352029273918758116719486183035370303904368952575940 : Int) * 1939058160487 * 74394966144191951127011337020689391777558959313015835227030799492994463889110894330344189473290219801795394994607239771608051 := rfl
  have hBridge22 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0) = N3.frac (-19457234290939735596418726931625074454867591487978828846541498245182481909749887998015352029273918758116719486183035370303904368952575940) (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19457234290939735596418726931625074454867591487978828846541498245182481909749887998015352029273918758116719486183035370303904368952575940 : Int) * (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) = (-38914468581879471192837453863250148909735182975957657693082996490364963819499775996030704058547837516233438972366070740607808737905151880 : Int) * 1 * 144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) = N3.frac (-38914468581879471192837453863250148909735182975957657693082996490364963819499775996030704058547837516233438972366070740607808737905151880) (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5478742165535108781924536506252484008417384695419875508307643986634401148239810838763774900311946777850060563793006809918647602992247524361221933808449792514247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259965095065 : Int) * (95275334362437343758578345338638256644307885769032634841993990942062193988273499579699973073085908812980104137973564977317275019775390625 : Int) * (5478742165535108781924536506252484008417384695419875508307643986634401148239810838763774900311946777850060563793006809918647602992247524361221933808449792514247 : Int) = (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 1939058160487 * 2825465618916302657735803608869136576541940950674708109492219221166471039492564494574467014158142292108992371603710703008330854102483650316766360481 := rfl
  have hBridge32 : ((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) = N3.frac (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625) (5478742165535108781924536506252484008417384695419875508307643986634401148239810838763774900311946777850060563793006809918647602992247524361221933808449792514247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1939058160487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-259965095065 : Int) * (-259965095065 : Int) * (3759946549751228248077169 : Int) = (67581850652154487354225 : Int) * 1939058160487 * 1939058160487 := rfl
  have hBridge37 : (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) = N3.frac (67581850652154487354225) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082E2LogY ^ 2) = (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogY) := pow_two q11EdgeS002G037082E2LogY
  have hBridge39 : (q11EdgeS002G037082E2LogY ^ 2) = N3.frac (67581850652154487354225) (3759946549751228248077169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3759946549751228248077169 - (67581850652154487354225 : Int) * 1) * (3759946549751228248077169 : Int) = (3692364699099073760722944 : Int) * 1 * 3759946549751228248077169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2)) = N3.frac (3692364699099073760722944) (3759946549751228248077169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5478742165535108781924536506252484008417384695419875508307643986634401148239810838763774900311946777850060563793006809918647602992247524361221933808449792514247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3759946549751228248077169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5380266421294182494512032730859166145202755475525229990992206695721601582237088157602599806887636774083235572969660651361148157507355264405171573125536202883072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3692364699099073760722944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 3759946549751228248077169 * (5380266421294182494512032730859166145202755475525229990992206695721601582237088157602599806887636774083235572969660651361148157507355264405171573125536202883072 : Int) = (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 5478742165535108781924536506252484008417384695419875508307643986634401148239810838763774900311946777850060563793006809918647602992247524361221933808449792514247 * (3692364699099073760722944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))) = N3.frac (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625) (5380266421294182494512032730859166145202755475525229990992206695721601582237088157602599806887636774083235572969660651361148157507355264405171573125536202883072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5380266421294182494512032730859166145202755475525229990992206695721601582237088157602599806887636774083235572969660651361148157507355264405171573125536202883072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * (2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 : Int) = (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 1 * 5380266421294182494512032730859166145202755475525229990992206695721601582237088157602599806887636774083235572969660651361148157507355264405171573125536202883072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2)))) = N3.frac (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625) (2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G037082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G037082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G037082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G037082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((104943316589 : Int) * 1099511627776 - (839546532711 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (839546532711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (839546532711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (839546532711 : Int) = (1 : Int) * 1099511627776 * (839546532711 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) / q11EdgeS002G037082E2LogDown) = N3.frac (1) (839546532711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-38914468581879471192837453863250148909735182975957657693082996490364963819499775996030704058547837516233438972366070740607808737905151880 : Int) * 2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 - (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837) * (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) = (-7982578337824214944579358923257819903834689177262056031553674113268865799712900045437207705309527319925916860054507445416432475582578914909263346540908144684915 : Int) * 144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 * 2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) = N3.frac (-7982578337824214944579358923257819903834689177262056031553674113268865799712900045437207705309527319925916860054507445416432475582578914909263346540908144684915) (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7982578337824214944579358923257819903834689177262056031553674113268865799712900045437207705309527319925916860054507445416432475582578914909263346540908144684915 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896) * (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Int) = (-23367433473691806489024573178849097061146224436749434295520275728530914240514141366053644753329649769012975664511354818376397232049389915755756381831447782721059083553461228303 : Int) * 29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogK : Rat) * L2.hi)) = N3.frac (-23367433473691806489024573178849097061146224436749434295520275728530914240514141366053644753329649769012975664511354818376397232049389915755756381831447782721059083553461228303) (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-38914468581879471192837453863250148909735182975957657693082996490364963819499775996030704058547837516233438972366070740607808737905151880 : Int) * 2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 + (24768261354880685235304903955209494006183367415075729549786399109411947167303991813456941044122718477478294078181897695785239969182659178775634765625 : Int) * 144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837) * (9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632 : Int) = (-2660859445759771064923994616027037338940026769708673982807336021057855006435279069252173295137824872318405684516661658565476908758434545195748281535948059947055 : Int) * 144256166201049487951374009661332375080788338732682562691628236083778777392094118710148641745647123028357280358190681636586853382019280837 * 2690133210647091247256016365429583072601377737762614995496103347860800791118544078801299903443818387041617786484830325680574078753677632202585786562768101441536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) = N3.frac (-2660859445759771064923994616027037338940026769708673982807336021057855006435279069252173295137824872318405684516661658565476908758434545195748281535948059947055) (9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (839546532711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2660859445759771064923994616027037338940026769708673982807336021057855006435279069252173295137824872318405684516661658565476908758434545195748281535948059947055 : Int) * 839546532711 + (1 : Int) * 9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632) * (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) = (-7982578337244066232079441377730679453064855529079345111571943469076639834909321824858861095934276459040401068127007098377778586564095057178607984553864901234829 : Int) * 9863821772372667906605393339908471266205051705129588316819045608822936234101328288938099645960667419152598550444377860828771622096817984742814550730149705285632 * 839546532711 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) / q11EdgeS002G037082E2LogDown)) = N3.frac (-7982578337244066232079441377730679453064855529079345111571943469076639834909321824858861095934276459040401068127007098377778586564095057178607984553864901234829) (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7982578337244066232079441377730679453064855529079345111571943469076639834909321824858861095934276459040401068127007098377778586564095057178607984553864901234829 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896) * (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Int) = (-23367433473415170025592690093521292277225237303617376272268284001453905280408010530410217750050984784014680648316408361680092204888196962218946464515190233741040998405421935857 : Int) * 29591465317118003719816180019725413798615155115388764950457136826468808702303984866814298937882002257457795651333133582486314866290453954228443652190449115856896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) / q11EdgeS002G037082E2LogDown)) + ((q11EdgeS002G037082E2LogK : Rat) * L2.lo)) = N3.frac (-23367433473415170025592690093521292277225237303617376272268284001453905280408010530410217750050984784014680648316408361680092204888196962218946464515190233741040998405421935857) (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1820850456075 : Int) * 14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 ≤ (-23367433473691806489024573178849097061146224436749434295520275728530914240514141366053644753329649769012975664511354818376397232049389915755756381831447782721059083553461228303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11227110592079378015670499500546402173487570844947774627186965429597900031882428903793106740042685307112287201007465643832539547273542398664861320696562087463054549664107855872 rfl
  have hInt115 : (-23367433473691806489024573178849097061146224436749434295520275728530914240514141366053644753329649769012975664511354818376397232049389915755756381831447782721059083553461228303 : Int) * 1099511627776 < ((-1820850456075 : Int)+1) * 14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2883199636801506021259670568063509649124788733847069499732369376114231803246348059829129005331041660440754090865099426551636166404080374614540292629724760536945450335892144127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogK : Rat) * L2.hi))) = N3.frac (-1820850456075) 1099511627776 := root129_rdn_cert (-1820850456075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1820850456052 : Int)-1) * 14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 < (-23367433473415170025592690093521292277225237303617376272268284001453905280408010530410217750050984784014680648316408361680092204888196962218946464515190233741040998405421935857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4965293766885599648902498512852856594796398426139484707489255935559960474580880394062546929470665862119239127128869793995830527644849909216332894985984730502306921772868435967 rfl
  have hInt119 : (-23367433473415170025592690093521292277225237303617376272268284001453905280408010530410217750050984784014680648316408361680092204888196962218946464515190233741040998405421935857 : Int) * 1099511627776 ≤ (-1820850456052 : Int) * 14110310228880884036930170068609911822612359578794844126919334805712131835128776963622235745373726967553041291872565070384175713677622773279401613326286848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9145016461995284388027671555757055227815961152655359419430078870152171360547896569559688815903061105433802164743695276388345186032772864063068718340302117497693078227131564032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) / q11EdgeS002G037082E2LogDown)) + ((q11EdgeS002G037082E2LogK : Rat) * L2.lo))) = N3.frac (-1820850456052) 1099511627776 := root129_rup_cert (-1820850456052 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082E2LogPositive.lo = N3.frac (-1820850456075) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G037082E2LogPositive.hi = N3.frac (-455212614013) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1820850456075 : Int) * 1099511627776 = (-1820850456075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogK : Rat) * L2.hi))) = q11EdgeS002G037082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1820850456052 : Int) * 274877906944 = (-455212614013 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082E2LogY * q11EdgeS002G037082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082E2LogY) * q11EdgeS002G037082E2LogP6) / ((1 : Rat) - (q11EdgeS002G037082E2LogY ^ 2))))) + ((q11EdgeS002G037082E2LogUp - q11EdgeS002G037082E2LogDown) / q11EdgeS002G037082E2LogDown)) + ((q11EdgeS002G037082E2LogK : Rat) * L2.lo))) = q11EdgeS002G037082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082E2LogValue : QI := ⟨((-1820850456075 : Rat) / 1099511627776), ((-455212614013 : Rat) / 274877906944)⟩
theorem q11EdgeS002G037082E2LogValue_exact : logI q11EdgeS002G037082E2LogArgument = q11EdgeS002G037082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082E2LogArgument q11EdgeS002G037082E2LogK q11EdgeS002G037082E2LogPositive q11EdgeS002G037082E2LogValue q11EdgeS002G037082E2LogK_exact q11EdgeS002G037082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2LogArgument = N3.frac (4850528855820782839712707288179507378133601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (4850528855820782839712707288179507378133601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850528855820782839712707288179507378133600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082E2LogPositive.lo = N3.frac (-1820850456075) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G037082E2LogPositive.hi = N3.frac (-455212614013) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G037082E2LogValue.lo = N3.frac (-1820850456075) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G037082E2LogValue.hi = N3.frac (-455212614013) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1820850456075 : Int) * 1099511627776 = (-1820850456075 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G037082E2LogPositive.lo = q11EdgeS002G037082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-455212614013 : Int) * 274877906944 = (-455212614013 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G037082E2LogPositive.hi = q11EdgeS002G037082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082E2AtanMagnitude : Rat := ((1944206890558289334449 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082E2AtanReduced : Rat := ((1034692428950000000000 : Rat) / 1944206890558289334449)
def q11EdgeS002G037082E2AtanRatio : Rat := ((125177967341710665551 : Rat) / 4923106210066578668898)
def q11EdgeS002G037082E2AtanDown : Rat := ((13978434017 : Rat) / 549755813888)
def q11EdgeS002G037082E2AtanUp : Rat := ((27956868035 : Rat) / 1099511627776)
def q11EdgeS002G037082E2AtanIndex : Nat := 2
theorem q11EdgeS002G037082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082E2AtanArgument = q11EdgeS002G037082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082E2AtanArgument = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (1944206890558289334449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1944206890558289334449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082E2AtanMagnitude = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1944206890558289334449 : Int) * 1034692428950000000000 = (1944206890558289334449 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082E2AtanArgument = q11EdgeS002G037082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082E2AtanMagnitude = q11EdgeS002G037082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G037082E2AtanMagnitude = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (1944206890558289334449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909514461608289334448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (1944206890558289334449 : Int) = (1034692428950000000000 : Int) * 1 * (1944206890558289334449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082E2AtanMagnitude) = N3.frac (1034692428950000000000) (1944206890558289334449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082E2AtanReduced = N3.frac (1034692428950000000000) (1944206890558289334449) := rfl
  have hInt14 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 1944206890558289334449 = (1034692428950000000000 : Int) * 1944206890558289334449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082E2AtanMagnitude) = q11EdgeS002G037082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082E2AtanIndex_exact : atIdx q11EdgeS002G037082E2AtanReduced = q11EdgeS002G037082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G037082E2AtanReduced = N3.frac (1034692428950000000000) (1944206890558289334449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1944206890558289334449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944206890558289334448 rfl
  have hInt12 : (1 : Int) * 1944206890558289334449 ≤ (1034692428950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6333332541041710665551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1944206890558289334449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944206890558289334448 rfl
  have hInt24 : (3 : Int) * 1944206890558289334449 ≤ (1034692428950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2444918759925131996653 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1944206890558289334449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1944206890558289334448 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1034692428950000000000 : Int) * 8 < (5 : Int) * 1944206890558289334449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443495021191446672244 rfl
  have hBridge37 : q11EdgeS002G037082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G037082E2AtanIndex]
theorem q11EdgeS002G037082E2AtanRatio_exact : (q11EdgeS002G037082E2AtanReduced - (q11EdgeS002G037082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082E2AtanReduced * ((q11EdgeS002G037082E2AtanIndex : Rat) / 4)) = q11EdgeS002G037082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G037082E2AtanReduced = N3.frac (1034692428950000000000) (1944206890558289334449) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G037082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G037082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G037082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3888413781116578668898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 2 - (1 : Int) * 1944206890558289334449) * (3888413781116578668898 : Int) = (125177967341710665551 : Int) * 1944206890558289334449 * 2 := rfl
  have hBridge16 : (q11EdgeS002G037082E2AtanReduced - ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (125177967341710665551) (3888413781116578668898) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (1 : Int) * (1944206890558289334449 : Int) = (517346214475000000000 : Int) * 1944206890558289334449 * 2 := rfl
  have hBridge22 : (q11EdgeS002G037082E2AtanReduced * ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (517346214475000000000) (1944206890558289334449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1944206890558289334449 + (517346214475000000000 : Int) * 1) * (1944206890558289334449 : Int) = (2461553105033289334449 : Int) * 1 * 1944206890558289334449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082E2AtanReduced * ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2461553105033289334449) (1944206890558289334449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3888413781116578668898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1944206890558289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4923106210066578668898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461553105033289334449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (125177967341710665551 : Int) * 1944206890558289334449 * (4923106210066578668898 : Int) = (125177967341710665551 : Int) * 3888413781116578668898 * (2461553105033289334449 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082E2AtanReduced - ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082E2AtanReduced * ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (125177967341710665551) (4923106210066578668898) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082E2AtanRatio = N3.frac (125177967341710665551) (4923106210066578668898) := rfl
  have hInt35 : (4923106210066578668898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4923106210066578668898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (125177967341710665551 : Int) * 4923106210066578668898 = (125177967341710665551 : Int) * 4923106210066578668898 := rfl
  have hBridge38 : ((q11EdgeS002G037082E2AtanReduced - ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082E2AtanReduced * ((q11EdgeS002G037082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082E2AtanDown_exact : rdn q11EdgeS002G037082E2AtanRatio = q11EdgeS002G037082E2AtanDown := by
  have hBridge1 : q11EdgeS002G037082E2AtanRatio = N3.frac (125177967341710665551) (4923106210066578668898) := rfl
  have hInt2 : 0 < (4923106210066578668898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27956868034 : Int) * 4923106210066578668898 ≤ (125177967341710665551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378039300139571738044 rfl
  have hInt4 : (125177967341710665551 : Int) * 1099511627776 < ((27956868034 : Int)+1) * 4923106210066578668898 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3545066909927006930853 rfl
  have hBridge5 : (rdn q11EdgeS002G037082E2AtanRatio) = N3.frac (27956868034) 1099511627776 := root129_rdn_cert (27956868034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27956868034 : Int) * 549755813888 = (13978434017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082E2AtanRatio) = q11EdgeS002G037082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082E2AtanUp_exact : rup q11EdgeS002G037082E2AtanRatio = q11EdgeS002G037082E2AtanUp := by
  have hBridge1 : q11EdgeS002G037082E2AtanRatio = N3.frac (125177967341710665551) (4923106210066578668898) := rfl
  have hInt2 : 0 < (4923106210066578668898 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((27956868035 : Int)-1) * 4923106210066578668898 < (125177967341710665551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378039300139571738043 rfl
  have hInt4 : (125177967341710665551 : Int) * 1099511627776 ≤ (27956868035 : Int) * 4923106210066578668898 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3545066909927006930854 rfl
  have hBridge5 : (rup q11EdgeS002G037082E2AtanRatio) = N3.frac (27956868035) 1099511627776 := root129_rup_cert (27956868035 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082E2AtanUp = N3.frac (27956868035) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27956868035 : Int) * 1099511627776 = (27956868035 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082E2AtanRatio) = q11EdgeS002G037082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082E2AtanH0 : Rat := ((8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G037082E2AtanH1 : Rat := ((9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G037082E2AtanH2 : Rat := ((19122810415033626893496531176609403536055790127963359878454317612095628037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G037082E2AtanH3 : Rat := ((9038496551005940545694313000016458480625393393855 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G037082E2AtanH4 : Rat := ((3322787434382121625635383 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G037082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082E2AtanP1 : Rat := ((195396617567622756289 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G037082E2AtanP2 : Rat := ((38179838156867821944367742083121489051521 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G037082E2AtanP3 : Rat := ((7460211235131232693357065654084568741310620264727286347765569 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G037082E2AtanP4 : Rat := ((1457700041684620083105124371888583710980660885943981872916398813306125472192413441 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G037082E2AtanP5 : Rat := ((284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G037082E2AtanP6 : Rat := ((55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G037082E2AtanH6_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 6 0 = q11EdgeS002G037082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082E2AtanH5_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 5 1 = q11EdgeS002G037082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-195396617567622756289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH6)) = q11EdgeS002G037082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 5 0 q11EdgeS002G037082E2AtanH6 q11EdgeS002G037082E2AtanH5 q11EdgeS002G037082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a6afcc2ebb915f96 : q11EdgeS002G037082E2AtanH4 = N3.frac (3322787434382121625635383) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanH4_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 4 2 = q11EdgeS002G037082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH4 = N3.frac (3322787434382121625635383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6afcc2ebb915f96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-195396617567622756289 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-195396617567622756289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH5) = N3.frac (-195396617567622756289) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-195396617567622756289 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322787434382121625635383 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH5)) = N3.frac (3322787434382121625635383) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322787434382121625635383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322787434382121625635383 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH5)) = q11EdgeS002G037082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 4 1 q11EdgeS002G037082E2AtanH5 q11EdgeS002G037082E2AtanH4 q11EdgeS002G037082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_884090846bf25282 : q11EdgeS002G037082E2AtanH3 = N3.frac (9038496551005940545694313000016458480625393393855) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanH3_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 3 3 = q11EdgeS002G037082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH3 = N3.frac (9038496551005940545694313000016458480625393393855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_884090846bf25282
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH4 = N3.frac (3322787434382121625635383) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a6afcc2ebb915f96
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-195396617567622756289 : Int) * (3322787434382121625635383 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-649261425574465812998128916506100499384173687 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH4) = N3.frac (-649261425574465812998128916506100499384173687) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-649261425574465812998128916506100499384173687 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9038496551005940545694313000016458480625393393855 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH4)) = N3.frac (9038496551005940545694313000016458480625393393855) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9038496551005940545694313000016458480625393393855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9038496551005940545694313000016458480625393393855 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH4)) = q11EdgeS002G037082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 3 2 q11EdgeS002G037082E2AtanH4 q11EdgeS002G037082E2AtanH3 q11EdgeS002G037082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_04f0aadec2e87368 : q11EdgeS002G037082E2AtanH2 = N3.frac (19122810415033626893496531176609403536055790127963359878454317612095628037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanH2_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 2 4 = q11EdgeS002G037082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH2 = N3.frac (19122810415033626893496531176609403536055790127963359878454317612095628037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04f0aadec2e87368
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH3 = N3.frac (9038496551005940545694313000016458480625393393855) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_884090846bf25282
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-195396617567622756289 : Int) * (9038496551005940545694313000016458480625393393855 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1766091653963185054522414724502203627736788578590330491239907255204095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH3) = N3.frac (-1766091653963185054522414724502203627736788578590330491239907255204095) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1766091653963185054522414724502203627736788578590330491239907255204095 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19122810415033626893496531176609403536055790127963359878454317612095628037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH3)) = N3.frac (19122810415033626893496531176609403536055790127963359878454317612095628037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19122810415033626893496531176609403536055790127963359878454317612095628037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19122810415033626893496531176609403536055790127963359878454317612095628037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH3)) = q11EdgeS002G037082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 2 3 q11EdgeS002G037082E2AtanH3 q11EdgeS002G037082E2AtanH2 q11EdgeS002G037082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0b54c35876439623 : q11EdgeS002G037082E2AtanH1 = N3.frac (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanH1_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 1 5 = q11EdgeS002G037082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH1 = N3.frac (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b54c35876439623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH2 = N3.frac (19122810415033626893496531176609403536055790127963359878454317612095628037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_04f0aadec2e87368
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-195396617567622756289 : Int) * (19122810415033626893496531176609403536055790127963359878454317612095628037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3736532473484478992002824833051444656460588794958288204315783198656479786870507940808446474693 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH2) = N3.frac (-3736532473484478992002824833051444656460588794958288204315783198656479786870507940808446474693) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3736532473484478992002824833051444656460588794958288204315783198656479786870507940808446474693 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH2)) = N3.frac (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH2)) = q11EdgeS002G037082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 1 4 q11EdgeS002G037082E2AtanH2 q11EdgeS002G037082E2AtanH1 q11EdgeS002G037082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3d003a04f1db2d9c : q11EdgeS002G037082E2AtanH0 = N3.frac (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanH0_exact : hsum (-q11EdgeS002G037082E2AtanDown ^ 2) 0 6 = q11EdgeS002G037082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge8 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (-195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082E2AtanH0 = N3.frac (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3d003a04f1db2d9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082E2AtanH1 = N3.frac (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b54c35876439623
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-195396617567622756289 : Int) * (9633236227247809056813661513549107509898710205431346201205188345842998923637503848608102531696187 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1882301775034109209656799200595543214994525910329355311484289274513426585328193210631283561921346746819087651291570043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH1) = N3.frac (-1882301775034109209656799200595543214994525910329355311484289274513426585328193210631283561921346746819087651291570043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1882301775034109209656799200595543214994525910329355311484289274513426585328193210631283561921346746819087651291570043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH1)) = N3.frac (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082E2AtanDown ^ 2)) * q11EdgeS002G037082E2AtanH1)) = q11EdgeS002G037082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082E2AtanDown ^ 2) 0 5 q11EdgeS002G037082E2AtanH1 q11EdgeS002G037082E2AtanH0 q11EdgeS002G037082E2AtanH1_exact hBridge33
theorem q11EdgeS002G037082E2AtanP0_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_98a770db79ad411d : q11EdgeS002G037082E2AtanP1 = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP1_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP1 = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98a770db79ad411d
  have hBridge2 : q11EdgeS002G037082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP0 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195396617567622756289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (195396617567622756289 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP0 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 0 q11EdgeS002G037082E2AtanP0 q11EdgeS002G037082E2AtanP1 q11EdgeS002G037082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f01ef7f213574ce : q11EdgeS002G037082E2AtanP2 = N3.frac (38179838156867821944367742083121489051521) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP2_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP2 = N3.frac (38179838156867821944367742083121489051521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f01ef7f213574ce
  have hBridge2 : q11EdgeS002G037082E2AtanP1 = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_98a770db79ad411d
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195396617567622756289 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (38179838156867821944367742083121489051521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP1 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (38179838156867821944367742083121489051521) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38179838156867821944367742083121489051521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (38179838156867821944367742083121489051521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP1 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 1 q11EdgeS002G037082E2AtanP1 q11EdgeS002G037082E2AtanP2 q11EdgeS002G037082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2f0cd13d0e7dcf30 : q11EdgeS002G037082E2AtanP3 = N3.frac (7460211235131232693357065654084568741310620264727286347765569) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP3_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP3 = N3.frac (7460211235131232693357065654084568741310620264727286347765569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f0cd13d0e7dcf30
  have hBridge2 : q11EdgeS002G037082E2AtanP2 = N3.frac (38179838156867821944367742083121489051521) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9f01ef7f213574ce
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38179838156867821944367742083121489051521 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7460211235131232693357065654084568741310620264727286347765569 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP2 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (7460211235131232693357065654084568741310620264727286347765569) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7460211235131232693357065654084568741310620264727286347765569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7460211235131232693357065654084568741310620264727286347765569 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP2 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 2 q11EdgeS002G037082E2AtanP2 q11EdgeS002G037082E2AtanP3 q11EdgeS002G037082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8913001afacaaf17 : q11EdgeS002G037082E2AtanP4 = N3.frac (1457700041684620083105124371888583710980660885943981872916398813306125472192413441) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP4_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP4 = N3.frac (1457700041684620083105124371888583710980660885943981872916398813306125472192413441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8913001afacaaf17
  have hBridge2 : q11EdgeS002G037082E2AtanP3 = N3.frac (7460211235131232693357065654084568741310620264727286347765569) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f0cd13d0e7dcf30
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7460211235131232693357065654084568741310620264727286347765569 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1457700041684620083105124371888583710980660885943981872916398813306125472192413441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP3 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (1457700041684620083105124371888583710980660885943981872916398813306125472192413441) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1457700041684620083105124371888583710980660885943981872916398813306125472192413441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1457700041684620083105124371888583710980660885943981872916398813306125472192413441 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP3 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 3 q11EdgeS002G037082E2AtanP3 q11EdgeS002G037082E2AtanP4 q11EdgeS002G037082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c31dab5b2cf3317a : q11EdgeS002G037082E2AtanP5 = N3.frac (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP5_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP5 = N3.frac (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c31dab5b2cf3317a
  have hBridge2 : q11EdgeS002G037082E2AtanP4 = N3.frac (1457700041684620083105124371888583710980660885943981872916398813306125472192413441) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8913001afacaaf17
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1457700041684620083105124371888583710980660885943981872916398813306125472192413441 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP4 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP4 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 4 q11EdgeS002G037082E2AtanP4 q11EdgeS002G037082E2AtanP5 q11EdgeS002G037082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5b947786bc81f794 : q11EdgeS002G037082E2AtanP6 = N3.frac (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanP6_exact : (q11EdgeS002G037082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G037082E2AtanP6 = N3.frac (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b947786bc81f794
  have hBridge2 : q11EdgeS002G037082E2AtanP5 = N3.frac (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c31dab5b2cf3317a
  have hBridge3 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13978434017 : Int) * (13978434017 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (195396617567622756289 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082E2AtanDown ^ 2) = (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanDown) := pow_two q11EdgeS002G037082E2AtanDown
  have hBridge10 : (q11EdgeS002G037082E2AtanDown ^ 2) = N3.frac (195396617567622756289) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284829657573357460672614404063214095758474643977027796731523900299490315920716828689858438135470880449 : Int) * (195396617567622756289 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082E2AtanP5 * (q11EdgeS002G037082E2AtanDown ^ 2)) = N3.frac (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082E2AtanP5 * (q11EdgeS002G037082E2AtanDown ^ 2)) = q11EdgeS002G037082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082E2AtanDown ^ 2) 5 q11EdgeS002G037082E2AtanP5 q11EdgeS002G037082E2AtanP6 q11EdgeS002G037082E2AtanP5_exact hBridge19
def q11EdgeS002G037082E2AtanSeries : QI := ⟨((479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503 : Rat) / (45045 * 2 ^ 507)), ((479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G037082E2AtanShifted : QI := ⟨((880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G037082E2AtanPositive : QI := ⟨((389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Rat) / (859165191650390625 * 2 ^ 507)), ((1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G037082E2AtanValue : QI := ⟨((297343010837 : Rat) / 274877906944), ((594686021675 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fa3e7ba8465958e5 : q11EdgeS002G037082E2AtanSeries.lo = N3.frac (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51cb549e7315be8b : q11EdgeS002G037082E2AtanSeries.hi = N3.frac (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanSeries_exact : atser q11EdgeS002G037082E2AtanRatio = q11EdgeS002G037082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082E2AtanRatio q11EdgeS002G037082E2AtanDown q11EdgeS002G037082E2AtanUp q11EdgeS002G037082E2AtanH0 q11EdgeS002G037082E2AtanP6 q11EdgeS002G037082E2AtanSeries
    q11EdgeS002G037082E2AtanDown_exact q11EdgeS002G037082E2AtanUp_exact q11EdgeS002G037082E2AtanH0_exact q11EdgeS002G037082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2AtanDown = N3.frac (13978434017) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G037082E2AtanUp = N3.frac (27956868035) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082E2AtanH0 = N3.frac (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3d003a04f1db2d9c
  have hBridge7 : q11EdgeS002G037082E2AtanP6 = N3.frac (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b947786bc81f794
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (13978434017 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13978434017 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13978434017 : Int) * (8735906592337405600905343133407252254199488454708088097772729256051017833461893231976596401121357545758458735479147946117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (122114293879663741993221574453077304024602060519290302470939140567714650770737369227083727281314561262849673653512526444177555861989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) = N3.frac (122114293879663741993221574453077304024602060519290302470939140567714650770737369227083727281314561262849673653512526444177555861989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13978434017 : Int) * (55654751672778272451780604138274396351964740540132818640861918151882116178445634245747546118179277137426612172358981893761 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) = N3.frac (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat)) = N3.frac (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((122114293879663741993221574453077304024602060519290302470939140567714650770737369227083727281314561262849673653512526444177555861989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) - ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat))) = N3.frac (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((122114293879663741993221574453077304024602060519290302470939140567714650770737369227083727281314561262849673653512526444177555861989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (777966273990451456538463989107265793646444633950771545787515942894138745362730495925897636252633509642274539431169059639235842467937 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (479788149149186099305442712642760789876590256748195271911934941019456193345067235105595874689741468707108253309088944309433453934405062836989934149467719913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) + ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat))) = N3.frac (479788149149186099305442712642760789876590256748195271911934941019456193345067235105595874689741468707108253309088944309433453934405062836989934149467719913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27956868035 : Int) * 549755813888 - (13978434017 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G037082E2AtanUp - q11EdgeS002G037082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((479788149149186099305442712642760789876590256748195271911934941019456193345067235105595874689741468707108253309088944309433453934405062836989934149467719913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) + ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G037082E2AtanUp - q11EdgeS002G037082E2AtanDown)) = N3.frac (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082E2AtanSeries.lo = N3.frac (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa3e7ba8465958e5
  have hBridge52 : q11EdgeS002G037082E2AtanSeries.hi = N3.frac (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51cb549e7315be8b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) - ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat))) = q11EdgeS002G037082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanH0) + ((q11EdgeS002G037082E2AtanDown * q11EdgeS002G037082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G037082E2AtanUp - q11EdgeS002G037082E2AtanDown)) = q11EdgeS002G037082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4d42490ffac8fe2 : q11EdgeS002G037082E2AtanShifted.lo = N3.frac (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a7704b548847786 : q11EdgeS002G037082E2AtanShifted.hi = N3.frac (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanShifted_exact : atanS q11EdgeS002G037082E2AtanReduced = q11EdgeS002G037082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082E2AtanReduced q11EdgeS002G037082E2AtanRatio q11EdgeS002G037082E2AtanIndex q11EdgeS002G037082E2AtanSeries q11EdgeS002G037082E2AtanShifted
    q11EdgeS002G037082E2AtanIndex_exact q11EdgeS002G037082E2AtanRatio_exact q11EdgeS002G037082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082E2AtanSeries.lo = N3.frac (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fa3e7ba8465958e5
  have hBridge9 : q11EdgeS002G037082E2AtanSeries.hi = N3.frac (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51cb549e7315be8b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (479788149149186099300051406364006961282778701303681919961965079706177346532759749621339493184377746370341782689858194087612491376147061253690029761164916503 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G037082E2AtanSeries.lo) = N3.frac (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (479788149166351524531148751468759819077766181582478182475453449990458479141737751459982635231528479011367896356073124498930983393429166116344614424323901673 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G037082E2AtanSeries.hi) = N3.frac (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082E2AtanShifted.lo = N3.frac (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4d42490ffac8fe2
  have hBridge21 : q11EdgeS002G037082E2AtanShifted.hi = N3.frac (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a7704b548847786
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G037082E2AtanSeries.lo) = q11EdgeS002G037082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G037082E2AtanSeries.hi) = q11EdgeS002G037082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a55e968ab767a0e2 : q11EdgeS002G037082E2AtanPositive.lo = N3.frac (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de10d1b880e7ee95 : q11EdgeS002G037082E2AtanPositive.hi = N3.frac (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G037082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082E2AtanPositive_exact : atanP q11EdgeS002G037082E2AtanMagnitude = q11EdgeS002G037082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082E2AtanMagnitude q11EdgeS002G037082E2AtanReduced q11EdgeS002G037082E2AtanShifted q11EdgeS002G037082E2AtanPositive
    q11EdgeS002G037082E2AtanReduced_exact q11EdgeS002G037082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2AtanMagnitude = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (1944206890558289334449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909514461608289334448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082E2AtanShifted.lo = N3.frac (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d4d42490ffac8fe2
  have hBridge24 : q11EdgeS002G037082E2AtanShifted.hi = N3.frac (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a7704b548847786
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (176057444320326999687444738056880798100780618132640024099349828764324029459338228428055340818971153427462604852705277959442310746625696466561667647513825200542181403023493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082E2AtanShifted.hi) = N3.frac (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (880287221599997975918114829340024554321553434662569077958928995703822830378357212708632540348488412839428094889428190375857947659257115296210448418208298620255924306068839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082E2AtanShifted.lo) = N3.frac (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082E2AtanPositive.lo = N3.frac (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a55e968ab767a0e2
  have hBridge46 : q11EdgeS002G037082E2AtanPositive.hi = N3.frac (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de10d1b880e7ee95
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082E2AtanShifted.hi) = q11EdgeS002G037082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082E2AtanShifted.lo) = q11EdgeS002G037082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082E2AtanValue_exact : atanI q11EdgeS002G037082E2AtanArgument = q11EdgeS002G037082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082E2AtanArgument q11EdgeS002G037082E2AtanMagnitude q11EdgeS002G037082E2AtanPositive q11EdgeS002G037082E2AtanValue
    q11EdgeS002G037082E2AtanMagnitude_exact q11EdgeS002G037082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2AtanArgument = N3.frac (1944206890558289334449) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (1944206890558289334449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1944206890558289334449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082E2AtanPositive.lo = N3.frac (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a55e968ab767a0e2
  have hBridge10 : q11EdgeS002G037082E2AtanPositive.hi = N3.frac (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_de10d1b880e7ee95
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1189372043348 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 263829579435789990005323130811051108080089339519021366793064994369603699560242748482296992718279335475969192105326543189920204866921182614883818001657273553964986875772928 rfl
  have hInt13 : (389405763161618726141973441334364281414098112676244901630332356945456662781499214262584452826045627614692591094507932353307425958934169143963326785557828709210868395124603 : Int) * 1099511627776 < ((1189372043348 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96155478993608717354892030061993823100571405022018314462488862260987967576106287955000129617707853876720482422324685810592957538131081862868094901817926446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS002G037082E2AtanPositive.lo) = N3.frac (1189372043348) 1099511627776 := root129_rdn_cert (1189372043348 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1189372043350 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1319147909618502114344072392289923401972510077945292346454872358535298378045266931280372822616971389104952739458015273608958652766468909520092999721338416577758799956279295 rfl
  have hInt17 : (1947028815809730653237975694076935810936845598403681673968998451458606622857218847160331219555004218282280312905037540921707977731733493481427352807276277540453122507258521 : Int) * 1099511627776 ≤ (1189372043350 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 480777382528491422457003412075301253930793644759906059822896924617659957636478250906112789062964557658495633180240871393607159258792412868666564796037583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS002G037082E2AtanPositive.hi) = N3.frac (1189372043350) 1099511627776 := root129_rup_cert (1189372043350 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082E2AtanValue.lo = N3.frac (297343010837) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G037082E2AtanValue.hi = N3.frac (594686021675) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1189372043348 : Int) * 274877906944 = (297343010837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082E2AtanPositive.lo) = q11EdgeS002G037082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1189372043350 : Int) * 549755813888 = (594686021675 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082E2AtanPositive.hi) = q11EdgeS002G037082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082E2 : EV := ⟨⟨((-531082922193 : Rat) / 1099511627776), ((-531082922187 : Rat) / 1099511627776)⟩, ⟨((-1820850456075 : Rat) / 2199023255552), ((-455212614013 : Rat) / 549755813888)⟩, ⟨((297343010837 : Rat) / 274877906944), ((594686021675 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G037082E2AtU_exact : edge q11EdgeS002G037082E2U q11EdgeS002G037082Y = q11EdgeS002G037082E2 := by
  refine q11Edge082_exact q11EdgeS002G037082E2U q11EdgeS002G037082Y q11EdgeS002G037082E2LogArgument q11EdgeS002G037082E2AtanArgument q11EdgeS002G037082E2LogValue q11EdgeS002G037082E2AtanValue q11EdgeS002G037082E2
    q11EdgeS002G037082E2LogArgument_exact q11EdgeS002G037082E2AtanArgument_exact q11EdgeS002G037082E2LogValue_exact q11EdgeS002G037082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082E2U = N3.frac (1944206890558289334449) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (1944206890558289334449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1944206890558289334449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082E2LogValue.lo = N3.frac (-1820850456075) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G037082E2LogValue.hi = N3.frac (-455212614013) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1820850456075 : Int) * (2199023255552 : Int) = (-1820850456075 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) = N3.frac (-1820850456075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-455212614013 : Int) * (549755813888 : Int) = (-455212614013 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) = N3.frac (-455212614013) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082E2AtanValue.lo = N3.frac (297343010837) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G037082E2AtanValue.hi = N3.frac (594686021675) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1820850456075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4019873711627 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4019873711627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1944206890558289334449 : Int) * (-4019873711627 : Int) * (11084902850794854253994977525760000 : Int) = (-7815466169319339129063269182938523 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) - (1 : Rat))) = N3.frac (-7815466169319339129063269182938523) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (297343010837 : Int) * (2165020088045869971483394048 : Int) = (480716503303502660204921875 : Int) * 1008166041246554801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.lo) = N3.frac (480716503303502660204921875) (2165020088045869971483394048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2165020088045869971483394048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7815466169319339129063269182938523 : Int) * 2165020088045869971483394048 + (480716503303502660204921875 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (-5354197672405405508814069182938523 : Int) * 11084902850794854253994977525760000 * 2165020088045869971483394048 := rfl
  have hBridge57 : ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.lo)) = N3.frac (-5354197672405405508814069182938523) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-455212614013 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1004968427901 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1004968427901) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1944206890558289334449 : Int) * (-1004968427901 : Int) * (2771225712698713563498744381440000 : Int) = (-1953866542318655592645107132061549 : Int) * 5040830206232774005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) - (1 : Rat))) = N3.frac (-1953866542318655592645107132061549) (2771225712698713563498744381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (594686021675 : Int) * (4330040176091739942966788096 : Int) = (961433006608622027330078125 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.hi) = N3.frac (961433006608622027330078125) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771225712698713563498744381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (213171208669131812576826490880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1953866542318655592645107132061549 : Int) * 4330040176091739942966788096 + (961433006608622027330078125 : Int) * 2771225712698713563498744381440000) * (213171208669131812576826490880000 : Int) = (-102965339853010576550296702466273 : Int) * 2771225712698713563498744381440000 * 4330040176091739942966788096 := rfl
  have hBridge77 : ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.hi)) = N3.frac (-102965339853010576550296702466273) (213171208669131812576826490880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-531082922193 : Int) * 11084902850794854253994977525760000 ≤ (-5354197672405405508814069182938523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4709661601674986062967982524465152 rfl
  have hInt80 : (-5354197672405405508814069182938523 : Int) * 1099511627776 < ((-531082922193 : Int)+1) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6375241249119868191026995001294847 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.lo))) = N3.frac (-531082922193) 1099511627776 := root129_rdn_cert (-531082922193 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (213171208669131812576826490880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-531082922187 : Int)-1) * 213171208669131812576826490880000 < (-102965339853010576550296702466273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57737859293160963543151675441151 rfl
  have hInt84 : (-102965339853010576550296702466273 : Int) * 1099511627776 ≤ (-531082922187 : Int) * 213171208669131812576826490880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155433349375970849033674815438848 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.hi))) = N3.frac (-531082922187) 1099511627776 := root129_rup_cert (-531082922187 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082E2.g.lo = N3.frac (-531082922193) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-531082922193 : Int) * 1099511627776 = (-531082922193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.lo))) = q11EdgeS002G037082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082E2.g.hi = N3.frac (-531082922187) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-531082922187 : Int) * 1099511627776 = (-531082922187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082E2AtanValue.hi))) = q11EdgeS002G037082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082E2.l.lo = N3.frac (-1820850456075) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1820850456075 : Int) * 2199023255552 = (-1820850456075 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.lo) = q11EdgeS002G037082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082E2.l.hi = N3.frac (-455212614013) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-455212614013 : Int) * 549755813888 = (-455212614013 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082E2LogValue.hi) = q11EdgeS002G037082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082E2.a.lo = N3.frac (297343010837) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (297343010837 : Int) * 274877906944 = (297343010837 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G037082E2AtanValue.lo = q11EdgeS002G037082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082E2.a.hi = N3.frac (594686021675) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (594686021675 : Int) * 549755813888 = (594686021675 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G037082E2AtanValue.hi = q11EdgeS002G037082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082E2_exact : edge (q11EdgeS002G037082X - 2) q11EdgeS002G037082Y = q11EdgeS002G037082E2 := by
  rw [q11EdgeS002G037082E2U_exact]
  exact q11EdgeS002G037082E2AtU_exact

end Li2Lean.P0.Q11Data
end
