/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P07U : Rat := ((800776415198278597483 : Rat) / 625077309286167975625)
def q11EdgeS000G014082P07LogArgument : Rat := ((641496253155051799576057991609825533935289 : Rat) / 390721642584435697333197296523310594140625)
def q11EdgeS000G014082P07AtanArgument : Rat := ((800776415198278597483 : Rat) / 15918103443750000000)
theorem q11EdgeS000G014082P07U_exact : q11EdgeS000G014082X - pinnedEdge 7 = q11EdgeS000G014082P07U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (36 : Int) * 5000618474289343805000) * (625077309286167975625 : Int) = (800776415198278597483 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 7) = N3.frac (800776415198278597483) (625077309286167975625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P07U = N3.frac (800776415198278597483) (625077309286167975625) := rfl
  have hInt9 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800776415198278597483 : Int) * 625077309286167975625 = (800776415198278597483 : Int) * 625077309286167975625 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 7) = q11EdgeS000G014082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P07LogArgument_exact : q11EdgeS000G014082P07U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P07LogArgument := by
  have hBridge1 : q11EdgeS000G014082P07U = N3.frac (800776415198278597483) (625077309286167975625) := rfl
  have hInt2 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800776415198278597483 : Int) * (800776415198278597483 : Int) * (390721642584435697333197296523310594140625 : Int) = (641242867137805873966643929109825533935289 : Int) * 625077309286167975625 * 625077309286167975625 := rfl
  have hBridge6 : (q11EdgeS000G014082P07U * q11EdgeS000G014082P07U) = N3.frac (641242867137805873966643929109825533935289) (390721642584435697333197296523310594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07U ^ 2) = (q11EdgeS000G014082P07U * q11EdgeS000G014082P07U) := pow_two q11EdgeS000G014082P07U
  have hBridge8 : (q11EdgeS000G014082P07U ^ 2) = N3.frac (641242867137805873966643929109825533935289) (390721642584435697333197296523310594140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641242867137805873966643929109825533935289 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 390721642584435697333197296523310594140625) * (390721642584435697333197296523310594140625 : Int) = (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P07U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P07LogArgument = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := rfl
  have hInt23 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 = (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 := rfl
  have hBridge26 : ((q11EdgeS000G014082P07U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P07AtanArgument_exact : q11EdgeS000G014082P07U / q11EdgeS000G014082Y = q11EdgeS000G014082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P07U = N3.frac (800776415198278597483) (625077309286167975625) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800776415198278597483 : Int) * 1000123694857868761 * (15918103443750000000 : Int) = (800776415198278597483 : Int) * 625077309286167975625 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P07U / q11EdgeS000G014082Y) = N3.frac (800776415198278597483) (15918103443750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P07AtanArgument = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hInt10 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800776415198278597483 : Int) * 15918103443750000000 = (800776415198278597483 : Int) * 15918103443750000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P07U / q11EdgeS000G014082Y) = q11EdgeS000G014082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P07LogK : Int := 1
def q11EdgeS000G014082P07LogDown : Rat := ((902602406221 : Rat) / 1099511627776)
def q11EdgeS000G014082P07LogUp : Rat := ((451301203111 : Rat) / 549755813888)
def q11EdgeS000G014082P07LogY : Rat := ((-196909221555 : Rat) / 2002114033997)
theorem q11EdgeS000G014082P07LogK_exact : logRed q11EdgeS000G014082P07LogArgument = q11EdgeS000G014082P07LogK := by
  have hBridge1 : q11EdgeS000G014082P07LogArgument = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := rfl
  have hInt2 : (390721642584435697333197296523310594140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (50887220885761361600714258814903554378484 : Int) * 641496253155051799576057991609825533935289 + (-83547871358661651085593713055718604017379 : Int) * 390721642584435697333197296523310594140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P07LogArgument.num = (641496253155051799576057991609825533935289 : Int) ∧ q11EdgeS000G014082P07LogArgument.den = (390721642584435697333197296523310594140625 : Nat) := N3.canonical hInt2 (50887220885761361600714258814903554378484) (-83547871358661651085593713055718604017379) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641496253155051799576057991609825533935289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641496253155051799576057991609825533935289 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641496253155051799576057991609825533935289 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390721642584435697333197296523310594140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390721642584435697333197296523310594140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390721642584435697333197296523310594140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641496253155051799576057991609825533935289 : Int) * 1 * (390721642584435697333197296523310594140625 : Int) = (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P07LogArgument / pow2z (0 : Int)) = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (390721642584435697333197296523310594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390721642584435697333197296523310594140624 rfl
  have hInt41 : (4 : Int) * 390721642584435697333197296523310594140625 < (641496253155051799576057991609825533935289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361602189127412609395384788736234225243366 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641496253155051799576057991609825533935289 : Int) - (Nat.log2 390721642584435697333197296523310594140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G014082P07LogDown_exact : rdn (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK) = q11EdgeS000G014082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogArgument = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := rfl
  have hInt10 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781443285168871394666394593046621188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641496253155051799576057991609825533935289 : Int) * 1 * (781443285168871394666394593046621188281250 : Int) = (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK) = N3.frac (641496253155051799576057991609825533935289) (781443285168871394666394593046621188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781443285168871394666394593046621188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902602406221 : Int) * 781443285168871394666394593046621188281250 ≤ (641496253155051799576057991609825533935289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49576716685723821748263716019398141331014 rfl
  have hInt18 : (641496253155051799576057991609825533935289 : Int) * 1099511627776 < ((902602406221 : Int)+1) * 781443285168871394666394593046621188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731866568483147572918130877027223046950235 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK)) = N3.frac (902602406221) 1099511627776 := root129_rdn_cert (902602406221 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P07LogDown = N3.frac (902602406221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902602406221 : Int) * 1099511627776 = (902602406221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK)) = q11EdgeS000G014082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P07LogUp_exact : rup (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK) = q11EdgeS000G014082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G014082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogArgument = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := rfl
  have hInt10 : (390721642584435697333197296523310594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781443285168871394666394593046621188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641496253155051799576057991609825533935289 : Int) * 1 * (781443285168871394666394593046621188281250 : Int) = (641496253155051799576057991609825533935289 : Int) * 390721642584435697333197296523310594140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK) = N3.frac (641496253155051799576057991609825533935289) (781443285168871394666394593046621188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781443285168871394666394593046621188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902602406222 : Int)-1) * 781443285168871394666394593046621188281250 < (641496253155051799576057991609825533935289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49576716685723821748263716019398141331013 rfl
  have hInt18 : (641496253155051799576057991609825533935289 : Int) * 1099511627776 ≤ (902602406222 : Int) * 781443285168871394666394593046621188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731866568483147572918130877027223046950236 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK)) = N3.frac (902602406222) 1099511627776 := root129_rup_cert (902602406222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P07LogUp = N3.frac (451301203111) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902602406222 : Int) * 549755813888 = (451301203111 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P07LogArgument / pow2z q11EdgeS000G014082P07LogK)) = q11EdgeS000G014082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P07LogY_exact : logCoordinate q11EdgeS000G014082P07LogDown = q11EdgeS000G014082P07LogY := by
  have hBridge1 : q11EdgeS000G014082P07LogDown = N3.frac (902602406221) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902602406221 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196909221555 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P07LogDown - (1 : Rat)) = N3.frac (-196909221555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902602406221 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002114033997 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P07LogDown + (1 : Rat)) = N3.frac (2002114033997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196909221555 : Int) * 1099511627776 * (2002114033997 : Int) = (-196909221555 : Int) * 1099511627776 * (2002114033997 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P07LogDown - (1 : Rat)) / (q11EdgeS000G014082P07LogDown + (1 : Rat))) = N3.frac (-196909221555) (2002114033997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P07LogDown = ((q11EdgeS000G014082P07LogDown - (1 : Rat)) / (q11EdgeS000G014082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P07LogDown = N3.frac (-196909221555) (2002114033997) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt23 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196909221555 : Int) * 2002114033997 = (-196909221555 : Int) * 2002114033997 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P07LogDown = q11EdgeS000G014082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P07LogH0 : Rat := ((11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964 : Rat) / 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539)
def q11EdgeS000G014082P07LogH1 : Rat := ((2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531 : Rat) / 8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513)
def q11EdgeS000G014082P07LogH2 : Rat := ((713408765205449026331449667735112110347030978902868908961457982814407050144 : Rat) / 3542383274860471162122022624577710932568228757272709810529316526325313580095)
def q11EdgeS000G014082P07LogH3 : Rat := ((25440793899610794189447468841001535048908778457313 : Rat) / 176745320651471564550064638709441126678735191608891)
def q11EdgeS000G014082P07LogH4 : Rat := ((44442025830205709879318324 : Rat) / 396837599907646306707804891)
def q11EdgeS000G014082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P07LogP1 : Rat := ((38773241533396076618025 : Rat) / 4008460605127740471796009)
def q11EdgeS000G014082P07LogP2 : Rat := ((1503364259007070538841671089551996121754900625 : Rat) / 16067756422861051322733148973585556970794108328081)
def q11EdgeS000G014082P07LogP3 : Rat := ((58290305527156164188643751844129841877171209295830255292519958765625 : Rat) / 64406968633826748402218593174140198773967795586776542009623936842278428729)
def q11EdgeS000G014082P07LogP4 : Rat := ((2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625 : Rat) / 258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561)
def q11EdgeS000G014082P07LogP5 : Rat := ((87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625 : Rat) / 1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049)
def q11EdgeS000G014082P07LogP6 : Rat := ((3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625 : Rat) / 4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441)
theorem q11EdgeS000G014082P07LogH6_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 6 0 = q11EdgeS000G014082P07LogH6 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P07LogH5_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 5 1 = q11EdgeS000G014082P07LogH5 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008460605127740471796009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH6)) = q11EdgeS000G014082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 5 0 q11EdgeS000G014082P07LogH6 q11EdgeS000G014082P07LogH5 q11EdgeS000G014082P07LogH6_exact hBridge32
theorem q11EdgeS000G014082P07LogH4_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 4 2 = q11EdgeS000G014082P07LogH4 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH4 = N3.frac (44442025830205709879318324) (396837599907646306707804891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44093066656405145189756099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (1 : Int) * (44093066656405145189756099 : Int) = (38773241533396076618025 : Int) * 4008460605127740471796009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH5) = N3.frac (38773241533396076618025) (44093066656405145189756099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44093066656405145189756099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396837599907646306707804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44093066656405145189756099 + (38773241533396076618025 : Int) * 9) * (396837599907646306707804891 : Int) = (44442025830205709879318324 : Int) * 9 * 44093066656405145189756099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH5)) = N3.frac (44442025830205709879318324) (396837599907646306707804891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396837599907646306707804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396837599907646306707804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44442025830205709879318324 : Int) * 396837599907646306707804891 = (44442025830205709879318324 : Int) * 396837599907646306707804891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH5)) = q11EdgeS000G014082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 4 1 q11EdgeS000G014082P07LogH5 q11EdgeS000G014082P07LogH4 q11EdgeS000G014082P07LogH5_exact hBridge32
theorem q11EdgeS000G014082P07LogH3_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 3 3 = q11EdgeS000G014082P07LogH3 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH3 = N3.frac (25440793899610794189447468841001535048908778457313) (176745320651471564550064638709441126678735191608891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH4 = N3.frac (44442025830205709879318324) (396837599907646306707804891) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396837599907646306707804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (44442025830205709879318324 : Int) * (176745320651471564550064638709441126678735191608891 : Int) = (191462377971999253723949025367088380518036798900 : Int) * 4008460605127740471796009 * 396837599907646306707804891 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH4) = N3.frac (191462377971999253723949025367088380518036798900) (176745320651471564550064638709441126678735191608891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176745320651471564550064638709441126678735191608891 + (191462377971999253723949025367088380518036798900 : Int) * 7) * (176745320651471564550064638709441126678735191608891 : Int) = (25440793899610794189447468841001535048908778457313 : Int) * 7 * 176745320651471564550064638709441126678735191608891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH4)) = N3.frac (25440793899610794189447468841001535048908778457313) (176745320651471564550064638709441126678735191608891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25440793899610794189447468841001535048908778457313 : Int) * 176745320651471564550064638709441126678735191608891 = (25440793899610794189447468841001535048908778457313 : Int) * 176745320651471564550064638709441126678735191608891 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH4)) = q11EdgeS000G014082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 3 2 q11EdgeS000G014082P07LogH4 q11EdgeS000G014082P07LogH3 q11EdgeS000G014082P07LogH4_exact hBridge32
theorem q11EdgeS000G014082P07LogH2_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 2 4 = q11EdgeS000G014082P07LogH2 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH2 = N3.frac (713408765205449026331449667735112110347030978902868908961457982814407050144) (3542383274860471162122022624577710932568228757272709810529316526325313580095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH3 = N3.frac (25440793899610794189447468841001535048908778457313) (176745320651471564550064638709441126678735191608891) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176745320651471564550064638709441126678735191608891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (708476654972094232424404524915542186513645751454541962105863305265062716019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (25440793899610794189447468841001535048908778457313 : Int) * (708476654972094232424404524915542186513645751454541962105863305265062716019 : Int) = (986422046670958781409028563913984766677045489665389371118935509868866825 : Int) * 4008460605127740471796009 * 176745320651471564550064638709441126678735191608891 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH3) = N3.frac (986422046670958781409028563913984766677045489665389371118935509868866825) (708476654972094232424404524915542186513645751454541962105863305265062716019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708476654972094232424404524915542186513645751454541962105863305265062716019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3542383274860471162122022624577710932568228757272709810529316526325313580095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 708476654972094232424404524915542186513645751454541962105863305265062716019 + (986422046670958781409028563913984766677045489665389371118935509868866825 : Int) * 5) * (3542383274860471162122022624577710932568228757272709810529316526325313580095 : Int) = (713408765205449026331449667735112110347030978902868908961457982814407050144 : Int) * 5 * 708476654972094232424404524915542186513645751454541962105863305265062716019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH3)) = N3.frac (713408765205449026331449667735112110347030978902868908961457982814407050144) (3542383274860471162122022624577710932568228757272709810529316526325313580095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3542383274860471162122022624577710932568228757272709810529316526325313580095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3542383274860471162122022624577710932568228757272709810529316526325313580095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (713408765205449026331449667735112110347030978902868908961457982814407050144 : Int) * 3542383274860471162122022624577710932568228757272709810529316526325313580095 = (713408765205449026331449667735112110347030978902868908961457982814407050144 : Int) * 3542383274860471162122022624577710932568228757272709810529316526325313580095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH3)) = q11EdgeS000G014082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 2 3 q11EdgeS000G014082P07LogH3 q11EdgeS000G014082P07LogH2 q11EdgeS000G014082P07LogH3_exact hBridge32
theorem q11EdgeS000G014082P07LogH1_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 1 5 = q11EdgeS000G014082P07LogH1 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH1 = N3.frac (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531) (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH2 = N3.frac (713408765205449026331449667735112110347030978902868908961457982814407050144) (3542383274860471162122022624577710932568228757272709810529316526325313580095) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3542383274860471162122022624577710932568228757272709810529316526325313580095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (713408765205449026331449667735112110347030978902868908961457982814407050144 : Int) * (2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171 : Int) = (5532234073070545199332188085155397735282162752128967238604510399585068712063524669283750421849120 : Int) * 4008460605127740471796009 * 3542383274860471162122022624577710932568228757272709810529316526325313580095 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH2) = N3.frac (5532234073070545199332188085155397735282162752128967238604510399585068712063524669283750421849120) (2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171 + (5532234073070545199332188085155397735282162752128967238604510399585068712063524669283750421849120 : Int) * 3) * (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 : Int) = (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531 : Int) * 3 * 2839900761108318247183532781461650470620671705230271679983248664968338603206565966444543612464568171 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH2)) = N3.frac (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531) (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531 : Int) * 8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 = (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531 : Int) * 8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH2)) = q11EdgeS000G014082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 1 4 q11EdgeS000G014082P07LogH2 q11EdgeS000G014082P07LogH1 q11EdgeS000G014082P07LogH2_exact hBridge32
theorem q11EdgeS000G014082P07LogH0_exact : hsum (q11EdgeS000G014082P07LogY ^ 2) 0 6 = q11EdgeS000G014082P07LogH0 := by
  have hBridge1 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt2 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge6 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge8 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P07LogH0 = N3.frac (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964) (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P07LogH1 = N3.frac (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531) (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513) := rfl
  have hInt19 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38773241533396076618025 : Int) * (2856497463327529882781529345717116663826518193486658581699062196167093809342756540452394863730115531 : Int) * (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) = (36918555361710505962678391563822152107357893504346606260904093455191120936429247653591194766089908156865217972953669015425 : Int) * 4008460605127740471796009 * 8519702283324954741550598344384951411862015115690815039949745994905015809619697899333630837393704513 := rfl
  have hBridge23 : ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH1) = N3.frac (36918555361710505962678391563822152107357893504346606260904093455191120936429247653591194766089908156865217972953669015425) (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 + (36918555361710505962678391563822152107357893504346606260904093455191120936429247653591194766089908156865217972953669015425 : Int) * 1) * (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) = (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964 : Int) * 1 * 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH1)) = N3.frac (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964) (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964 : Int) * 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 = (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964 : Int) * 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P07LogY ^ 2) * q11EdgeS000G014082P07LogH1)) = q11EdgeS000G014082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 0 5 q11EdgeS000G014082P07LogH1 q11EdgeS000G014082P07LogH0 q11EdgeS000G014082P07LogH1_exact hBridge32
theorem q11EdgeS000G014082P07LogP0_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P07LogP0 := by
  have hBridge1 : q11EdgeS000G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P07LogP1_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P07LogP1 := by
  have hBridge1 : q11EdgeS000G014082P07LogP1 = N3.frac (38773241533396076618025) (4008460605127740471796009) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38773241533396076618025 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 1 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP0 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38773241533396076618025 : Int) * 4008460605127740471796009 = (38773241533396076618025 : Int) * 4008460605127740471796009 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP0 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 0 q11EdgeS000G014082P07LogP0 q11EdgeS000G014082P07LogP1 q11EdgeS000G014082P07LogP0_exact hBridge19
theorem q11EdgeS000G014082P07LogP2_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P07LogP2 := by
  have hBridge1 : q11EdgeS000G014082P07LogP2 = N3.frac (1503364259007070538841671089551996121754900625) (16067756422861051322733148973585556970794108328081) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP1 = N3.frac (38773241533396076618025) (4008460605127740471796009) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16067756422861051322733148973585556970794108328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38773241533396076618025 : Int) * (38773241533396076618025 : Int) * (16067756422861051322733148973585556970794108328081 : Int) = (1503364259007070538841671089551996121754900625 : Int) * 4008460605127740471796009 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP1 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (1503364259007070538841671089551996121754900625) (16067756422861051322733148973585556970794108328081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16067756422861051322733148973585556970794108328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16067756422861051322733148973585556970794108328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1503364259007070538841671089551996121754900625 : Int) * 16067756422861051322733148973585556970794108328081 = (1503364259007070538841671089551996121754900625 : Int) * 16067756422861051322733148973585556970794108328081 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP1 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 1 q11EdgeS000G014082P07LogP1 q11EdgeS000G014082P07LogP2 q11EdgeS000G014082P07LogP1_exact hBridge19
theorem q11EdgeS000G014082P07LogP3_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P07LogP3 := by
  have hBridge1 : q11EdgeS000G014082P07LogP3 = N3.frac (58290305527156164188643751844129841877171209295830255292519958765625) (64406968633826748402218593174140198773967795586776542009623936842278428729) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP2 = N3.frac (1503364259007070538841671089551996121754900625) (16067756422861051322733148973585556970794108328081) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (16067756422861051322733148973585556970794108328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64406968633826748402218593174140198773967795586776542009623936842278428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1503364259007070538841671089551996121754900625 : Int) * (38773241533396076618025 : Int) * (64406968633826748402218593174140198773967795586776542009623936842278428729 : Int) = (58290305527156164188643751844129841877171209295830255292519958765625 : Int) * 16067756422861051322733148973585556970794108328081 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP2 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (58290305527156164188643751844129841877171209295830255292519958765625) (64406968633826748402218593174140198773967795586776542009623936842278428729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64406968633826748402218593174140198773967795586776542009623936842278428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64406968633826748402218593174140198773967795586776542009623936842278428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58290305527156164188643751844129841877171209295830255292519958765625 : Int) * 64406968633826748402218593174140198773967795586776542009623936842278428729 = (58290305527156164188643751844129841877171209295830255292519958765625 : Int) * 64406968633826748402218593174140198773967795586776542009623936842278428729 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP2 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 2 q11EdgeS000G014082P07LogP2 q11EdgeS000G014082P07LogP3 q11EdgeS000G014082P07LogP2_exact hBridge19
theorem q11EdgeS000G014082P07LogP4_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P07LogP4 := by
  have hBridge1 : q11EdgeS000G014082P07LogP4 = N3.frac (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625) (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP3 = N3.frac (58290305527156164188643751844129841877171209295830255292519958765625) (64406968633826748402218593174140198773967795586776542009623936842278428729) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (64406968633826748402218593174140198773967795586776542009623936842278428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58290305527156164188643751844129841877171209295830255292519958765625 : Int) * (38773241533396076618025 : Int) * (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 : Int) = (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625 : Int) * 64406968633826748402218593174140198773967795586776542009623936842278428729 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP3 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625) (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625 : Int) * 258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 = (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625 : Int) * 258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP3 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 3 q11EdgeS000G014082P07LogP3 q11EdgeS000G014082P07LogP4 q11EdgeS000G014082P07LogP3_exact hBridge19
theorem q11EdgeS000G014082P07LogP5_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P07LogP5 := by
  have hBridge1 : q11EdgeS000G014082P07LogP5 = N3.frac (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625) (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP4 = N3.frac (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625) (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2260104095259878271772929144251630162658627721540609328257719818693512325050826203625390625 : Int) * (38773241533396076618025 : Int) * (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 : Int) = (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625 : Int) * 258172796464392567925775707405604588238242882293661061816658969542576236655142360585867601133142561 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP4 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625) (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625 : Int) * 1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 = (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625 : Int) * 1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP4 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 4 q11EdgeS000G014082P07LogP4 q11EdgeS000G014082P07LogP5 q11EdgeS000G014082P07LogP4_exact hBridge19
theorem q11EdgeS000G014082P07LogP6_exact : (q11EdgeS000G014082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P07LogP6 := by
  have hBridge1 : q11EdgeS000G014082P07LogP6 = N3.frac (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625) (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441) := rfl
  have hBridge2 : q11EdgeS000G014082P07LogP5 = N3.frac (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625) (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049) := rfl
  have hBridge3 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hInt4 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge8 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge10 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge9.trans hBridge8
  have hInt11 : (1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87631561976128875022065382860320458421954193118042422263064768587478606610694233430087496683562822837769541015625 : Int) * (38773241533396076618025 : Int) * (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 : Int) = (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625 : Int) * 1034875483943180008610514998097935493666621861313334516190072514973826695412655355785506916164969094237293052762677907839049 * 4008460605127740471796009 := rfl
  have hBridge15 : (q11EdgeS000G014082P07LogP5 * (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625) (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625 : Int) * 4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 = (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625 : Int) * 4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 := rfl
  have hBridge19 : (q11EdgeS000G014082P07LogP5 * (q11EdgeS000G014082P07LogY ^ 2)) = q11EdgeS000G014082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07LogY ^ 2) 5 q11EdgeS000G014082P07LogP5 q11EdgeS000G014082P07LogP6 q11EdgeS000G014082P07LogP5_exact hBridge19
def q11EdgeS000G014082P07LogPositive : QI := ⟨((272573302191 : Rat) / 549755813888), ((17035831387 : Rat) / 34359738368)⟩
theorem q11EdgeS000G014082P07LogPositive_exact : logPos q11EdgeS000G014082P07LogArgument q11EdgeS000G014082P07LogK = q11EdgeS000G014082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P07LogArgument q11EdgeS000G014082P07LogK q11EdgeS000G014082P07LogDown q11EdgeS000G014082P07LogUp q11EdgeS000G014082P07LogY q11EdgeS000G014082P07LogH0 q11EdgeS000G014082P07LogP6 q11EdgeS000G014082P07LogPositive
    q11EdgeS000G014082P07LogDown_exact q11EdgeS000G014082P07LogUp_exact q11EdgeS000G014082P07LogY_exact q11EdgeS000G014082P07LogH0_exact q11EdgeS000G014082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07LogDown = N3.frac (902602406221) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P07LogUp = N3.frac (451301203111) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G014082P07LogY = N3.frac (-196909221555) (2002114033997) := rfl
  have hBridge7 : q11EdgeS000G014082P07LogH0 = N3.frac (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964) (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539) := rfl
  have hBridge8 : q11EdgeS000G014082P07LogP6 = N3.frac (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625) (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902602406221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902602406220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002114033997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002114033996 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196909221555 : Int) * 1 < (0 : Int) * 2002114033997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196909221554 rfl
  have hBridge16 : q11EdgeS000G014082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P07LogY) = N3.frac (196909221555) (2002114033997) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196909221555) (2002114033997))
  have hInt18 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196909221555 : Int) * (11420548878736690600678343370641112582440198367951026284351701758167284770475638161294167272580749944767088798362410655244964 : Int) * (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) = (-2248811389442869837996457948059936319887415222973018046015037671040244907622364757432286009005832967502196701069102640897523339073999020 : Int) * 2002114033997 * 11383630323374980094715664979077290430332840474446679678090797664712093649539208913640576077814660036610223580389456986229539 := rfl
  have hBridge22 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0) = N3.frac (-2248811389442869837996457948059936319887415222973018046015037671040244907622364757432286009005832967502196701069102640897523339073999020) (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2248811389442869837996457948059936319887415222973018046015037671040244907622364757432286009005832967502196701069102640897523339073999020 : Int) * (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) = (-4497622778885739675992915896119872639774830445946036092030075342080489815244729514864572018011665935004393402138205281795046678147998040 : Int) * 1 * 22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) = N3.frac (-4497622778885739675992915896119872639774830445946036092030075342080489815244729514864572018011665935004393402138205281795046678147998040) (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8305284774810376872415166141416958171691580611616473999706218197606037765273771506614938621411874512176298845558045782935514583592166953497874261100129761327677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196909221555 : Int) * (3397759718449212464265865104761611090269456487767470463767848709483492914000395796463468758009476751834390855266584244992950273681640625 : Int) * (8305284774810376872415166141416958171691580611616473999706218197606037765273771506614938621411874512176298845558045782935514583592166953497874261100129761327677 : Int) = (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 2002114033997 * 4148257608598742605507835109273042375077522551715806297255776399246699998143817819424650251899761900840857964467256891936314329969866190193132555441 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) = N3.frac (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875) (8305284774810376872415166141416958171691580611616473999706218197606037765273771506614938621411874512176298845558045782935514583592166953497874261100129761327677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002114033997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196909221555 : Int) * (-196909221555 : Int) * (4008460605127740471796009 : Int) = (38773241533396076618025 : Int) * 2002114033997 * 2002114033997 := rfl
  have hBridge37 : (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) = N3.frac (38773241533396076618025) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P07LogY ^ 2) = (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogY) := pow_two q11EdgeS000G014082P07LogY
  have hBridge39 : (q11EdgeS000G014082P07LogY ^ 2) = N3.frac (38773241533396076618025) (4008460605127740471796009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008460605127740471796009 - (38773241533396076618025 : Int) * 1) * (4008460605127740471796009 : Int) = (3969687363594344395177984 : Int) * 1 * 4008460605127740471796009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2)) = N3.frac (3969687363594344395177984) (4008460605127740471796009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8305284774810376872415166141416958171691580611616473999706218197606037765273771506614938621411874512176298845558045782935514583592166953497874261100129761327677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008460605127740471796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8224948993995812111260204383015087329305012236478500033063400189155618572986554662375451326062764208804022481710161030203765425612620550622259988172357188452352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969687363594344395177984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 4008460605127740471796009 * (8224948993995812111260204383015087329305012236478500033063400189155618572986554662375451326062764208804022481710161030203765425612620550622259988172357188452352 : Int) = (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 8305284774810376872415166141416958171691580611616473999706218197606037765273771506614938621411874512176298845558045782935514583592166953497874261100129761327677 * (3969687363594344395177984 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))) = N3.frac (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875) (8224948993995812111260204383015087329305012236478500033063400189155618572986554662375451326062764208804022481710161030203765425612620550622259988172357188452352) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8224948993995812111260204383015087329305012236478500033063400189155618572986554662375451326062764208804022481710161030203765425612620550622259988172357188452352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * (4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 : Int) = (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 1 * 8224948993995812111260204383015087329305012236478500033063400189155618572986554662375451326062764208804022481710161030203765425612620550622259988172357188452352 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2)))) = N3.frac (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875) (4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G014082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G014082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G014082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451301203111 : Int) * 1099511627776 - (902602406221 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902602406221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902602406221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902602406221 : Int) = (1 : Int) * 1099511627776 * (902602406221 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) / q11EdgeS000G014082P07LogDown) = N3.frac (1) (902602406221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4497622778885739675992915896119872639774830445946036092030075342080489815244729514864572018011665935004393402138205281795046678147998040 : Int) * 4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 - (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383) * (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) = (-8927078155785760003909279136820347474446093361579287750641569380503522444750003064164578259485510749265106054666029655714117708592381243659593098407243691966305 : Int) * 22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 * 4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) = N3.frac (-8927078155785760003909279136820347474446093361579287750641569380503522444750003064164578259485510749265106054666029655714117708592381243659593098407243691966305) (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8927078155785760003909279136820347474446093361579287750641569380503522444750003064164578259485510749265106054666029655714117708592381243659593098407243691966305 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) * (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Int) = (10694967734394453229764026296147115810392091030617792116238084672656895756239181686208504051695815522706802577718218455960600726481145463544833359833092650674703658389358668331 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogK : Rat) * L2.lo)) = N3.frac (10694967734394453229764026296147115810392091030617792116238084672656895756239181686208504051695815522706802577718218455960600726481145463544833359833092650674703658389358668331) (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4497622778885739675992915896119872639774830445946036092030075342080489815244729514864572018011665935004393402138205281795046678147998040 : Int) * 4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 + (669050221190770398141394752337247363632613512199236988871981921621405935818176497243515855134708738516579821588153775685389244853476059364013671875 : Int) * 22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383) * (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) = (-8927078155771040899043082188061236789894673919579370253373186166748338842474332133576578376546153400452142462418664899639178325527302680272816625101235391185055 : Int) * 22791326028262855001130757153968812546326047333681917246784848291740236872270591518309073770496485182002838438065628347028336406291637383 * 4112474496997906055630102191507543664652506118239250016531700094577809286493277331187725663031382104402011240855080515101882712806310275311129994086178594226176 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) = N3.frac (-8927078155771040899043082188061236789894673919579370253373186166748338842474332133576578376546153400452142462418664899639178325527302680272816625101235391185055) (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902602406221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8927078155771040899043082188061236789894673919579370253373186166748338842474332133576578376546153400452142462418664899639178325527302680272816625101235391185055 : Int) * 902602406221 + (1 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) * (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) = (-8927078155720922243082064570693456107656714707296272725948616907821480968778923092018206270391292622435203549886363690617398564758187931523858544487718065684639 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 * 902602406221 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) / q11EdgeS000G014082P07LogDown)) = N3.frac (-8927078155720922243082064570693456107656714707296272725948616907821480968778923092018206270391292622435203549886363690617398564758187931523858544487718065684639) (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8927078155720922243082064570693456107656714707296272725948616907821480968778923092018206270391292622435203549886363690617398564758187931523858544487718065684639 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936) * (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Int) = (10694967734425370283402699976258938097666122564044838894442110913951123941012115967169887819417775675081531489629711360740579129326337036593355957985441664627954748408083092949 : Int) * 45237219466976966611931124106582980311177567300631750181848701040355902151426050643064982293345203148422123649405885666120709840869413028422429934947964536487936 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) / q11EdgeS000G014082P07LogDown)) + ((q11EdgeS000G014082P07LogK : Rat) * L2.hi)) = N3.frac (10694967734425370283402699976258938097666122564044838894442110913951123941012115967169887819417775675081531489629711360740579129326337036593355957985441664627954748408083092949) (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545146604382 : Int) * 21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 ≤ (10694967734394453229764026296147115810392091030617792116238084672656895756239181686208504051695815522706802577718218455960600726481145463544833359833092650674703658389358668331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6517133142112902568099147801189264762560429128094452572739322259141793338702955977820116182211080954522684172099905287254850307839610629412387048130675526105987813313511161856 rfl
  have hInt115 : (10694967734394453229764026296147115810392091030617792116238084672656895756239181686208504051695815522706802577718218455960600726481145463544833359833092650674703658389358668331 : Int) * 1099511627776 < ((545146604382 : Int)+1) * 21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15053654033531479246824674652587562244341105572600466146480219786621175750531420282491478920740542556039317842730629488536656383553961714615337186902342841894012186686488838143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogK : Rat) * L2.lo))) = N3.frac (545146604382) 1099511627776 := root129_rdn_cert (545146604382 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545146604384 : Int)-1) * 21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 < (10694967734425370283402699976258938097666122564044838894442110913951123941012115967169887819417775675081531489629711360740579129326337036593355957985441664627954748408083092949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940005938764522518613366129718338847984453275004864255955560606645492457191772362904815598206635306495561534177995357904599833585130811794657182905299911839986244219698151423 rfl
  have hInt119 : (10694967734425370283402699976258938097666122564044838894442110913951123941012115967169887819417775675081531489629711360740579129326337036593355957985441664627954748408083092949 : Int) * 1099511627776 ≤ (545146604384 : Int) * 21570787175644381814923822453776827006901534700694918719219542045762969089234376260311595102951623510562002014830534775791506691393572344027724235033018368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2630781236879859296310456324058488158917081425690054463263981439117476632042603897406779504744988204066440480652539417886906857808441532233067052127718456160013755780301848576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) / q11EdgeS000G014082P07LogDown)) + ((q11EdgeS000G014082P07LogK : Rat) * L2.hi))) = N3.frac (545146604384) 1099511627776 := root129_rup_cert (545146604384 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P07LogPositive.lo = N3.frac (272573302191) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G014082P07LogPositive.hi = N3.frac (17035831387) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545146604382 : Int) * 549755813888 = (272573302191 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogK : Rat) * L2.lo))) = q11EdgeS000G014082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545146604384 : Int) * 34359738368 = (17035831387 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P07LogY * q11EdgeS000G014082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P07LogY) * q11EdgeS000G014082P07LogP6) / ((1 : Rat) - (q11EdgeS000G014082P07LogY ^ 2))))) + ((q11EdgeS000G014082P07LogUp - q11EdgeS000G014082P07LogDown) / q11EdgeS000G014082P07LogDown)) + ((q11EdgeS000G014082P07LogK : Rat) * L2.hi))) = q11EdgeS000G014082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P07LogValue : QI := ⟨((272573302191 : Rat) / 549755813888), ((17035831387 : Rat) / 34359738368)⟩
theorem q11EdgeS000G014082P07LogValue_exact : logI q11EdgeS000G014082P07LogArgument = q11EdgeS000G014082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P07LogArgument q11EdgeS000G014082P07LogK q11EdgeS000G014082P07LogPositive q11EdgeS000G014082P07LogValue q11EdgeS000G014082P07LogK_exact q11EdgeS000G014082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07LogArgument = N3.frac (641496253155051799576057991609825533935289) (390721642584435697333197296523310594140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390721642584435697333197296523310594140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390721642584435697333197296523310594140624 rfl
  have hInt7 : (0 : Int) * 390721642584435697333197296523310594140625 < (641496253155051799576057991609825533935289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641496253155051799576057991609825533935288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P07LogPositive.lo = N3.frac (272573302191) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082P07LogPositive.hi = N3.frac (17035831387) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G014082P07LogValue.lo = N3.frac (272573302191) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082P07LogValue.hi = N3.frac (17035831387) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272573302191 : Int) * 549755813888 = (272573302191 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082P07LogPositive.lo = q11EdgeS000G014082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17035831387 : Int) * 34359738368 = (17035831387 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G014082P07LogPositive.hi = q11EdgeS000G014082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P07AtanMagnitude : Rat := ((800776415198278597483 : Rat) / 15918103443750000000)
def q11EdgeS000G014082P07AtanReduced : Rat := ((15918103443750000000 : Rat) / 800776415198278597483)
def q11EdgeS000G014082P07AtanRatio : Rat := ((15918103443750000000 : Rat) / 800776415198278597483)
def q11EdgeS000G014082P07AtanDown : Rat := ((21856462673 : Rat) / 1099511627776)
def q11EdgeS000G014082P07AtanUp : Rat := ((10928231337 : Rat) / 549755813888)
def q11EdgeS000G014082P07AtanIndex : Nat := 0
theorem q11EdgeS000G014082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P07AtanArgument = q11EdgeS000G014082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P07AtanArgument = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15918103443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15918103443749999999 rfl
  have hInt5 : (0 : Int) * 15918103443750000000 ≤ (800776415198278597483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800776415198278597483 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P07AtanMagnitude = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hInt8 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800776415198278597483 : Int) * 15918103443750000000 = (800776415198278597483 : Int) * 15918103443750000000 := rfl
  have hBridge11 : q11EdgeS000G014082P07AtanArgument = q11EdgeS000G014082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P07AtanMagnitude = q11EdgeS000G014082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P07AtanMagnitude = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15918103443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15918103443749999999 rfl
  have hInt5 : (1 : Int) * 15918103443750000000 < (800776415198278597483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784858311754528597482 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15918103443750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15918103443750000000 * (800776415198278597483 : Int) = (15918103443750000000 : Int) * 1 * (800776415198278597483 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P07AtanMagnitude) = N3.frac (15918103443750000000) (800776415198278597483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P07AtanReduced = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hInt14 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15918103443750000000 : Int) * 800776415198278597483 = (15918103443750000000 : Int) * 800776415198278597483 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P07AtanMagnitude) = q11EdgeS000G014082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P07AtanIndex_exact : atIdx q11EdgeS000G014082P07AtanReduced = q11EdgeS000G014082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P07AtanReduced = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800776415198278597483 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800776415198278597482 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15918103443750000000 : Int) * 8 < (1 : Int) * 800776415198278597483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673431587648278597482 rfl
  have hBridge13 : q11EdgeS000G014082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P07AtanIndex]
theorem q11EdgeS000G014082P07AtanRatio_exact : (q11EdgeS000G014082P07AtanReduced - (q11EdgeS000G014082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P07AtanReduced * ((q11EdgeS000G014082P07AtanIndex : Rat) / 4)) = q11EdgeS000G014082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P07AtanReduced = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15918103443750000000 : Int) * 1 - (0 : Int) * 800776415198278597483) * (800776415198278597483 : Int) = (15918103443750000000 : Int) * 800776415198278597483 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P07AtanReduced - ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (15918103443750000000) (800776415198278597483) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15918103443750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800776415198278597483 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P07AtanReduced * ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P07AtanReduced * ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15918103443750000000 : Int) * 1 * (800776415198278597483 : Int) = (15918103443750000000 : Int) * 800776415198278597483 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P07AtanReduced - ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P07AtanReduced * ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15918103443750000000) (800776415198278597483) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P07AtanRatio = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hInt35 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800776415198278597483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15918103443750000000 : Int) * 800776415198278597483 = (15918103443750000000 : Int) * 800776415198278597483 := rfl
  have hBridge38 : ((q11EdgeS000G014082P07AtanReduced - ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P07AtanReduced * ((q11EdgeS000G014082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P07AtanDown_exact : rdn q11EdgeS000G014082P07AtanRatio = q11EdgeS000G014082P07AtanDown := by
  have hBridge1 : q11EdgeS000G014082P07AtanRatio = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hInt2 : 0 < (800776415198278597483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21856462673 : Int) * 800776415198278597483 ≤ (15918103443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344387693858018747941 rfl
  have hInt4 : (15918103443750000000 : Int) * 1099511627776 < ((21856462673 : Int)+1) * 800776415198278597483 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456388721340259849541 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P07AtanRatio) = N3.frac (21856462673) 1099511627776 := root129_rdn_cert (21856462673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21856462673 : Int) * 1099511627776 = (21856462673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P07AtanRatio) = q11EdgeS000G014082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P07AtanUp_exact : rup q11EdgeS000G014082P07AtanRatio = q11EdgeS000G014082P07AtanUp := by
  have hBridge1 : q11EdgeS000G014082P07AtanRatio = N3.frac (15918103443750000000) (800776415198278597483) := rfl
  have hInt2 : 0 < (800776415198278597483 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21856462674 : Int)-1) * 800776415198278597483 < (15918103443750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344387693858018747940 rfl
  have hInt4 : (15918103443750000000 : Int) * 1099511627776 ≤ (21856462674 : Int) * 800776415198278597483 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456388721340259849542 rfl
  have hBridge5 : (rup q11EdgeS000G014082P07AtanRatio) = N3.frac (21856462674) 1099511627776 := root129_rup_cert (21856462674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P07AtanUp = N3.frac (10928231337) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21856462674 : Int) * 549755813888 = (10928231337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P07AtanRatio) = q11EdgeS000G014082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P07AtanH0 : Rat := ((8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G014082P07AtanH1 : Rat := ((2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G014082P07AtanH2 : Rat := ((1224079529612510021013664832470145490546762284378136033175262393958122501413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G014082P07AtanH3 : Rat := ((144644208213190345724415571273449987445682227846399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G014082P07AtanH4 : Rat := ((13293884671115734741023575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G014082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P07AtanP1 : Rat := ((477704960576242304929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G014082P07AtanP2 : Rat := ((228202029359149214784886689669886617695041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G014082P07AtanP3 : Rat := ((109013241438430864670237176975369190880013051806042263053157089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G014082P07AtanP4 : Rat := ((52076166203634000184324040716123604679961830925915833880435164985400017815675991681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G014082P07AtanP5 : Rat := ((24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G014082P07AtanP6 : Rat := ((11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G014082P07AtanH6_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 6 0 = q11EdgeS000G014082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P07AtanH5_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 5 1 = q11EdgeS000G014082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-477704960576242304929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH6)) = q11EdgeS000G014082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 5 0 q11EdgeS000G014082P07AtanH6 q11EdgeS000G014082P07AtanH5 q11EdgeS000G014082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d5ea5f0b5b481cd : q11EdgeS000G014082P07AtanH4 = N3.frac (13293884671115734741023575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanH4_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 4 2 = q11EdgeS000G014082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH4 = N3.frac (13293884671115734741023575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d5ea5f0b5b481cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-477704960576242304929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-477704960576242304929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH5) = N3.frac (-477704960576242304929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-477704960576242304929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293884671115734741023575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH5)) = N3.frac (13293884671115734741023575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293884671115734741023575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293884671115734741023575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH5)) = q11EdgeS000G014082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 4 1 q11EdgeS000G014082P07AtanH5 q11EdgeS000G014082P07AtanH4 q11EdgeS000G014082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6760f9a0f123f070 : q11EdgeS000G014082P07AtanH3 = N3.frac (144644208213190345724415571273449987445682227846399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanH3_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 3 3 = q11EdgeS000G014082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH3 = N3.frac (144644208213190345724415571273449987445682227846399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6760f9a0f123f070
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH4 = N3.frac (13293884671115734741023575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d5ea5f0b5b481cd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-477704960576242304929 : Int) * (13293884671115734741023575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6350554652720453964175309351718785750727701175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH4) = N3.frac (-6350554652720453964175309351718785750727701175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6350554652720453964175309351718785750727701175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144644208213190345724415571273449987445682227846399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH4)) = N3.frac (144644208213190345724415571273449987445682227846399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144644208213190345724415571273449987445682227846399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144644208213190345724415571273449987445682227846399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH4)) = q11EdgeS000G014082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 3 2 q11EdgeS000G014082P07AtanH4 q11EdgeS000G014082P07AtanH3 q11EdgeS000G014082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89c7017ab83a55aa : q11EdgeS000G014082P07AtanH2 = N3.frac (1224079529612510021013664832470145490546762284378136033175262393958122501413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanH2_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 2 4 = q11EdgeS000G014082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH2 = N3.frac (1224079529612510021013664832470145490546762284378136033175262393958122501413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c7017ab83a55aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH3 = N3.frac (144644208213190345724415571273449987445682227846399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6760f9a0f123f070
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-477704960576242304929 : Int) * (144644208213190345724415571273449987445682227846399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-69097255782063877512067108939408184336811231333580960602140707532600671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH3) = N3.frac (-69097255782063877512067108939408184336811231333580960602140707532600671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-69097255782063877512067108939408184336811231333580960602140707532600671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224079529612510021013664832470145490546762284378136033175262393958122501413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH3)) = N3.frac (1224079529612510021013664832470145490546762284378136033175262393958122501413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224079529612510021013664832470145490546762284378136033175262393958122501413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224079529612510021013664832470145490546762284378136033175262393958122501413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH3)) = q11EdgeS000G014082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 2 3 q11EdgeS000G014082P07AtanH3 q11EdgeS000G014082P07AtanH2 q11EdgeS000G014082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2c7ab2254530052 : q11EdgeS000G014082P07AtanH1 = N3.frac (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanH1_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 1 5 = q11EdgeS000G014082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH1 = N3.frac (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2c7ab2254530052
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH2 = N3.frac (1224079529612510021013664832470145490546762284378136033175262393958122501413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c7017ab83a55aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-477704960576242304929 : Int) * (1224079529612510021013664832470145490546762284378136033175262393958122501413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-584748863435729324648250802990582000823886733241007777810849872064891163731400062195566179364677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH2) = N3.frac (-584748863435729324648250802990582000823886733241007777810849872064891163731400062195566179364677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-584748863435729324648250802990582000823886733241007777810849872064891163731400062195566179364677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH2)) = N3.frac (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH2)) = q11EdgeS000G014082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 1 4 q11EdgeS000G014082P07AtanH2 q11EdgeS000G014082P07AtanH1 q11EdgeS000G014082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98a94fbc9614574d : q11EdgeS000G014082P07AtanH0 = N3.frac (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanH0_exact : hsum (-q11EdgeS000G014082P07AtanDown ^ 2) 0 6 = q11EdgeS000G014082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge8 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (-477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P07AtanH0 = N3.frac (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98a94fbc9614574d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P07AtanH1 = N3.frac (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2c7ab2254530052
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-477704960576242304929 : Int) * (2466480277625215415841601819822842110365299836588692941511022207162598892112908435214325644232380603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1178249863785032705456669721309105850440526643946151078092860672187465437967122158200766178926833286013750713569510892187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH1) = N3.frac (-1178249863785032705456669721309105850440526643946151078092860672187465437967122158200766178926833286013750713569510892187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1178249863785032705456669721309105850440526643946151078092860672187465437967122158200766178926833286013750713569510892187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH1)) = N3.frac (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P07AtanDown ^ 2)) * q11EdgeS000G014082P07AtanH1)) = q11EdgeS000G014082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P07AtanDown ^ 2) 0 5 q11EdgeS000G014082P07AtanH1 q11EdgeS000G014082P07AtanH0 q11EdgeS000G014082P07AtanH1_exact hBridge33
theorem q11EdgeS000G014082P07AtanP0_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c0a64f5bf377e77 : q11EdgeS000G014082P07AtanP1 = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP1_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP1 = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c0a64f5bf377e77
  have hBridge2 : q11EdgeS000G014082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP0 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (477704960576242304929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (477704960576242304929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP0 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 0 q11EdgeS000G014082P07AtanP0 q11EdgeS000G014082P07AtanP1 q11EdgeS000G014082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d951e429b40efe8f : q11EdgeS000G014082P07AtanP2 = N3.frac (228202029359149214784886689669886617695041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP2_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP2 = N3.frac (228202029359149214784886689669886617695041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d951e429b40efe8f
  have hBridge2 : q11EdgeS000G014082P07AtanP1 = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c0a64f5bf377e77
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (477704960576242304929 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (228202029359149214784886689669886617695041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP1 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (228202029359149214784886689669886617695041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228202029359149214784886689669886617695041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (228202029359149214784886689669886617695041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP1 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 1 q11EdgeS000G014082P07AtanP1 q11EdgeS000G014082P07AtanP2 q11EdgeS000G014082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f32e6eedd3f32863 : q11EdgeS000G014082P07AtanP3 = N3.frac (109013241438430864670237176975369190880013051806042263053157089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP3_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP3 = N3.frac (109013241438430864670237176975369190880013051806042263053157089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f32e6eedd3f32863
  have hBridge2 : q11EdgeS000G014082P07AtanP2 = N3.frac (228202029359149214784886689669886617695041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d951e429b40efe8f
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228202029359149214784886689669886617695041 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (109013241438430864670237176975369190880013051806042263053157089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP2 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (109013241438430864670237176975369190880013051806042263053157089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109013241438430864670237176975369190880013051806042263053157089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (109013241438430864670237176975369190880013051806042263053157089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP2 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 2 q11EdgeS000G014082P07AtanP2 q11EdgeS000G014082P07AtanP3 q11EdgeS000G014082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27bb0511610ca2d9 : q11EdgeS000G014082P07AtanP4 = N3.frac (52076166203634000184324040716123604679961830925915833880435164985400017815675991681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP4_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP4 = N3.frac (52076166203634000184324040716123604679961830925915833880435164985400017815675991681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27bb0511610ca2d9
  have hBridge2 : q11EdgeS000G014082P07AtanP3 = N3.frac (109013241438430864670237176975369190880013051806042263053157089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f32e6eedd3f32863
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109013241438430864670237176975369190880013051806042263053157089 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (52076166203634000184324040716123604679961830925915833880435164985400017815675991681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP3 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (52076166203634000184324040716123604679961830925915833880435164985400017815675991681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52076166203634000184324040716123604679961830925915833880435164985400017815675991681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (52076166203634000184324040716123604679961830925915833880435164985400017815675991681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP3 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 3 q11EdgeS000G014082P07AtanP3 q11EdgeS000G014082P07AtanP4 q11EdgeS000G014082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c6b8346eb4fb3397 : q11EdgeS000G014082P07AtanP5 = N3.frac (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP5_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP5 = N3.frac (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6b8346eb4fb3397
  have hBridge2 : q11EdgeS000G014082P07AtanP4 = N3.frac (52076166203634000184324040716123604679961830925915833880435164985400017815675991681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_27bb0511610ca2d9
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52076166203634000184324040716123604679961830925915833880435164985400017815675991681 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP4 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP4 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 4 q11EdgeS000G014082P07AtanP4 q11EdgeS000G014082P07AtanP5 q11EdgeS000G014082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e22f1bbaecd07703 : q11EdgeS000G014082P07AtanP6 = N3.frac (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanP6_exact : (q11EdgeS000G014082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P07AtanP6 = N3.frac (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e22f1bbaecd07703
  have hBridge2 : q11EdgeS000G014082P07AtanP5 = N3.frac (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6b8346eb4fb3397
  have hBridge3 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21856462673 : Int) * (21856462673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (477704960576242304929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P07AtanDown ^ 2) = (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanDown) := pow_two q11EdgeS000G014082P07AtanDown
  have hBridge10 : (q11EdgeS000G014082P07AtanDown ^ 2) = N3.frac (477704960576242304929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24877042923268821957740256339461494004782888978836603219712659627462945763368087878115235074507269295649 : Int) * (477704960576242304929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P07AtanP5 * (q11EdgeS000G014082P07AtanDown ^ 2)) = N3.frac (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P07AtanP5 * (q11EdgeS000G014082P07AtanDown ^ 2)) = q11EdgeS000G014082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P07AtanDown ^ 2) 5 q11EdgeS000G014082P07AtanP5 q11EdgeS000G014082P07AtanP6 q11EdgeS000G014082P07AtanP5_exact hBridge19
def q11EdgeS000G014082P07AtanSeries : QI := ⟨((3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Rat) / (45045 * 2 ^ 520)), ((3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G014082P07AtanShifted : QI := ⟨((3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Rat) / (45045 * 2 ^ 520)), ((3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G014082P07AtanPositive : QI := ⟨((4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G014082P07AtanValue : QI := ⟨((852627620835 : Rat) / 549755813888), ((213156905209 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_790ef67ae39966b3 : q11EdgeS000G014082P07AtanSeries.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_94c7074c64423e79 : q11EdgeS000G014082P07AtanSeries.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanSeries_exact : atser q11EdgeS000G014082P07AtanRatio = q11EdgeS000G014082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P07AtanRatio q11EdgeS000G014082P07AtanDown q11EdgeS000G014082P07AtanUp q11EdgeS000G014082P07AtanH0 q11EdgeS000G014082P07AtanP6 q11EdgeS000G014082P07AtanSeries
    q11EdgeS000G014082P07AtanDown_exact q11EdgeS000G014082P07AtanUp_exact q11EdgeS000G014082P07AtanH0_exact q11EdgeS000G014082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07AtanDown = N3.frac (21856462673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G014082P07AtanUp = N3.frac (10928231337) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G014082P07AtanH0 = N3.frac (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98a94fbc9614574d
  have hBridge7 : q11EdgeS000G014082P07AtanP6 = N3.frac (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e22f1bbaecd07703
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21856462673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21856462673 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21856462673 : Int) * (8946317577707353230452303261269127038701990045509313320880141809741156544850387617233520382936750752639390740172000553655653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (195534856197964542799006733136804841728685071800491877871678490971554255814372147325645849774041758944967499942031171700710113489940469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) = N3.frac (195534856197964542799006733136804841728685071800491877871678490971554255814372147325645849774041758944967499942031171700710113489940469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21856462673 : Int) * (11883886808913620216491524897042970960437645352277587282993022619031047000182012220314865619786639974191967626930490110953921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) = N3.frac (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat)) = N3.frac (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((195534856197964542799006733136804841728685071800491877871678490971554255814372147325645849774041758944967499942031171700710113489940469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) - ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat))) = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((195534856197964542799006733136804841728685071800491877871678490971554255814372147325645849774041758944967499942031171700710113489940469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (259739728449177623943045192933069862873828355386067021985236486592296778187586774299341712725877706820016423774430646675660002759490833 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3073032771800588198258341722749951970748444521903541449933145495482443225819611163959935329796262248267412094554548082729850586118103069573587032278254122011417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) + ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat))) = N3.frac (3073032771800588198258341722749951970748444521903541449933145495482443225819611163959935329796262248267412094554548082729850586118103069573587032278254122011417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10928231337 : Int) * 1099511627776 - (21856462673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G014082P07AtanUp - q11EdgeS000G014082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3073032771800588198258341722749951970748444521903541449933145495482443225819611163959935329796262248267412094554548082729850586118103069573587032278254122011417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) + ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P07AtanUp - q11EdgeS000G014082P07AtanDown)) = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P07AtanSeries.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_790ef67ae39966b3
  have hBridge52 : q11EdgeS000G014082P07AtanSeries.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94c7074c64423e79
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) - ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat))) = q11EdgeS000G014082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanH0) + ((q11EdgeS000G014082P07AtanDown * q11EdgeS000G014082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P07AtanUp - q11EdgeS000G014082P07AtanDown)) = q11EdgeS000G014082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26a136e3427814ae : q11EdgeS000G014082P07AtanShifted.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_45a5e852d3aa1d88 : q11EdgeS000G014082P07AtanShifted.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanShifted_exact : atanS q11EdgeS000G014082P07AtanReduced = q11EdgeS000G014082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P07AtanReduced q11EdgeS000G014082P07AtanRatio q11EdgeS000G014082P07AtanIndex q11EdgeS000G014082P07AtanSeries q11EdgeS000G014082P07AtanShifted
    q11EdgeS000G014082P07AtanIndex_exact q11EdgeS000G014082P07AtanRatio_exact q11EdgeS000G014082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07AtanSeries.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_790ef67ae39966b3
  have hBridge5 : q11EdgeS000G014082P07AtanSeries.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94c7074c64423e79
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P07AtanSeries.lo) = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P07AtanSeries.hi) = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P07AtanShifted.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a136e3427814ae
  have hBridge17 : q11EdgeS000G014082P07AtanShifted.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a5e852d3aa1d88
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P07AtanSeries.lo) = q11EdgeS000G014082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P07AtanSeries.hi) = q11EdgeS000G014082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8c63dd6c608ba6b6 : q11EdgeS000G014082P07AtanPositive.lo = N3.frac (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82e6e02c7e92b916 : q11EdgeS000G014082P07AtanPositive.hi = N3.frac (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G014082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P07AtanPositive_exact : atanP q11EdgeS000G014082P07AtanMagnitude = q11EdgeS000G014082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P07AtanMagnitude q11EdgeS000G014082P07AtanReduced q11EdgeS000G014082P07AtanShifted q11EdgeS000G014082P07AtanPositive
    q11EdgeS000G014082P07AtanReduced_exact q11EdgeS000G014082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07AtanMagnitude = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15918103443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15918103443749999999 rfl
  have hInt7 : (1 : Int) * 15918103443750000000 < (800776415198278597483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784858311754528597482 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P07AtanShifted.lo = N3.frac (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26a136e3427814ae
  have hBridge24 : q11EdgeS000G014082P07AtanShifted.hi = N3.frac (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a5e852d3aa1d88
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3073032771941207361707325592812536017964477698145987053269489120972893951065936033935071672154581436679907090395442486842214347446428523638060573089875962989337 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P07AtanShifted.hi) = N3.frac (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3073032771800588198256541726431799169814519218716515275783429864979617781357253475107850713123422271921517656485357750221587872301346265192124708459130850538727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P07AtanShifted.lo) = N3.frac (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P07AtanPositive.lo = N3.frac (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c63dd6c608ba6b6
  have hBridge46 : q11EdgeS000G014082P07AtanPositive.hi = N3.frac (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82e6e02c7e92b916
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P07AtanShifted.hi) = q11EdgeS000G014082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P07AtanShifted.lo) = q11EdgeS000G014082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P07AtanValue_exact : atanI q11EdgeS000G014082P07AtanArgument = q11EdgeS000G014082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P07AtanArgument q11EdgeS000G014082P07AtanMagnitude q11EdgeS000G014082P07AtanPositive q11EdgeS000G014082P07AtanValue
    q11EdgeS000G014082P07AtanMagnitude_exact q11EdgeS000G014082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07AtanArgument = N3.frac (800776415198278597483) (15918103443750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15918103443750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15918103443749999999 rfl
  have hInt7 : (0 : Int) * 15918103443750000000 ≤ (800776415198278597483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800776415198278597483 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P07AtanPositive.lo = N3.frac (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c63dd6c608ba6b6
  have hBridge10 : q11EdgeS000G014082P07AtanPositive.hi = N3.frac (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82e6e02c7e92b916
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705255241670 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1059331605211748058005500932256943743397921617039946554734682745138384207593054848188606373481621246449767783165452379253381163754381503770431109962167629760112748749737951232 rfl
  have hInt13 : (4573661147130598696264763449220911874881131968018891356856687608504443513862568686808054813957195079003239236919017898109451117531826246129950177669002637361767796171770999307 : Int) * 1099511627776 < ((1705255241670 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1889665993441886152689381665615040332834051202240250514110814448379422729587916458305731652694785808727466030565066488718822662667806646831312560543101208639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P07AtanPositive.lo) = N3.frac (1705255241670) 1099511627776 := root129_rdn_cert (1705255241670 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705255241672 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1059331621461782466807431245194833483987908995367031429650083389231490507972342334143177083700768388750535317994589040874728719642299564547230438476426503865878453218101428223 rfl
  have hInt17 : (4573661147133280793971059337985907357033658018265435721235918366002815861696662096825540488639269200610600862236478392869831047189030977052108252324618695768634890073613749749 : Int) * 1099511627776 ≤ (1705255241672 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1889665977191851743887451352677150592244063823913165639195413804286316429208628972351160942475638666426698495735929827097475106779888586054513232028842334534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G014082P07AtanPositive.hi) = N3.frac (1705255241672) 1099511627776 := root129_rup_cert (1705255241672 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P07AtanValue.lo = N3.frac (852627620835) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082P07AtanValue.hi = N3.frac (213156905209) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705255241670 : Int) * 549755813888 = (852627620835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P07AtanPositive.lo) = q11EdgeS000G014082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705255241672 : Int) * 137438953472 = (213156905209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P07AtanPositive.hi) = q11EdgeS000G014082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P07 : EV := ⟨⟨((-507975788901 : Rat) / 549755813888), ((-126993947225 : Rat) / 137438953472)⟩, ⟨((272573302191 : Rat) / 1099511627776), ((17035831387 : Rat) / 68719476736)⟩, ⟨((852627620835 : Rat) / 549755813888), ((213156905209 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G014082P07AtU_exact : edge q11EdgeS000G014082P07U q11EdgeS000G014082Y = q11EdgeS000G014082P07 := by
  refine q11Edge082_exact q11EdgeS000G014082P07U q11EdgeS000G014082Y q11EdgeS000G014082P07LogArgument q11EdgeS000G014082P07AtanArgument q11EdgeS000G014082P07LogValue q11EdgeS000G014082P07AtanValue q11EdgeS000G014082P07
    q11EdgeS000G014082P07LogArgument_exact q11EdgeS000G014082P07AtanArgument_exact q11EdgeS000G014082P07LogValue_exact q11EdgeS000G014082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P07U = N3.frac (800776415198278597483) (625077309286167975625) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (625077309286167975625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625077309286167975624 rfl
  have hInt18 : (0 : Int) * 625077309286167975625 ≤ (800776415198278597483 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800776415198278597483 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P07LogValue.lo = N3.frac (272573302191) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082P07LogValue.hi = N3.frac (17035831387) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272573302191 : Int) * (1099511627776 : Int) = (272573302191 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) = N3.frac (272573302191) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (17035831387 : Int) * (68719476736 : Int) = (17035831387 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) = N3.frac (17035831387) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P07AtanValue.lo = N3.frac (852627620835) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082P07AtanValue.hi = N3.frac (213156905209) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272573302191 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826938325585 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826938325585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137455953963815350296161288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800776415198278597483 : Int) * (-826938325585 : Int) * (137455953963815350296161288192000 : Int) = (-132438541590404649835386843100511 : Int) * 625077309286167975625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) - (1 : Rat))) = N3.frac (-132438541590404649835386843100511) (137455953963815350296161288192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (852627620835 : Int) * (4295498561369229696755040256 : Int) = (169652683343124784381640625 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.lo) = N3.frac (169652683343124784381640625) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137455953963815350296161288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137455953963815350296161288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-132438541590404649835386843100511 : Int) * 4295498561369229696755040256 + (169652683343124784381640625 : Int) * 137455953963815350296161288192000) * (137455953963815350296161288192000 : Int) = (-127009655723424656735174343100511 : Int) * 137455953963815350296161288192000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.lo)) = N3.frac (-127009655723424656735174343100511) (137455953963815350296161288192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((17035831387 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51683645349 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) - (1 : Rat)) = N3.frac (-51683645349) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625077309286167975625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (42954985613692296967550402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800776415198278597483 : Int) * (-51683645349 : Int) * (42954985613692296967550402560000 : Int) = (-41387044246951404547608496056567 : Int) * 625077309286167975625 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) - (1 : Rat))) = N3.frac (-41387044246951404547608496056567) (42954985613692296967550402560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (213156905209 : Int) * (1073874640342307424188760064 : Int) = (42413170835830940168671875 : Int) * 1000123694857868761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.hi) = N3.frac (42413170835830940168671875) (1073874640342307424188760064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (42954985613692296967550402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42954985613692296967550402560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-41387044246951404547608496056567 : Int) * 1073874640342307424188760064 + (42413170835830940168671875 : Int) * 42954985613692296967550402560000) * (42954985613692296967550402560000 : Int) = (-39690517413518166940861621056567 : Int) * 42954985613692296967550402560000 * 1073874640342307424188760064 := rfl
  have hBridge77 : ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.hi)) = N3.frac (-39690517413518166940861621056567) (42954985613692296967550402560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137455953963815350296161288192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1015951577802 : Int) * 137455953963815350296161288192000 ≤ (-127009655723424656735174343100511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85281968986804984940867526590464 rfl
  have hInt80 : (-127009655723424656735174343100511 : Int) * 1099511627776 < ((-1015951577802 : Int)+1) * 137455953963815350296161288192000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52173984977010365355293761601535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.lo))) = N3.frac (-1015951577802) 1099511627776 := root129_rdn_cert (-1015951577802 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42954985613692296967550402560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1015951577800 : Int)-1) * 42954985613692296967550402560000 < (-39690517413518166940861621056567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40912333408207882952650426155007 rfl
  have hInt84 : (-39690517413518166940861621056567 : Int) * 1099511627776 ≤ (-1015951577800 : Int) * 42954985613692296967550402560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2042652205484414014899976404992 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.hi))) = N3.frac (-1015951577800) 1099511627776 := root129_rup_cert (-1015951577800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P07.g.lo = N3.frac (-507975788901) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1015951577802 : Int) * 549755813888 = (-507975788901 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.lo))) = q11EdgeS000G014082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P07.g.hi = N3.frac (-126993947225) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1015951577800 : Int) * 137438953472 = (-126993947225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P07AtanValue.hi))) = q11EdgeS000G014082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P07.l.lo = N3.frac (272573302191) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272573302191 : Int) * 1099511627776 = (272573302191 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.lo) = q11EdgeS000G014082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P07.l.hi = N3.frac (17035831387) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (17035831387 : Int) * 68719476736 = (17035831387 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P07LogValue.hi) = q11EdgeS000G014082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P07.a.lo = N3.frac (852627620835) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852627620835 : Int) * 549755813888 = (852627620835 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082P07AtanValue.lo = q11EdgeS000G014082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P07.a.hi = N3.frac (213156905209) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213156905209 : Int) * 137438953472 = (213156905209 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G014082P07AtanValue.hi = q11EdgeS000G014082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P07_exact : edge (q11EdgeS000G014082X - pinnedEdge 7) q11EdgeS000G014082Y = q11EdgeS000G014082P07 := by
  rw [q11EdgeS000G014082P07U_exact]
  exact q11EdgeS000G014082P07AtU_exact

end Li2Lean.P0.Q11Data
end
