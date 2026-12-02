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
def q11EdgeS002G037082P07U : Rat := ((794366665126495823603 : Rat) / 630103775779096750625)
def q11EdgeS002G037082P07LogArgument : Rat := ((647746342766166149800239543879001291901609 : Rat) / 397030768251074232925083965584433437890625)
def q11EdgeS002G037082P07AtanArgument : Rat := ((794366665126495823603 : Rat) / 129336553618750000000)
theorem q11EdgeS002G037082P07U_exact : q11EdgeS002G037082X - pinnedEdge 7 = q11EdgeS002G037082P07U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 32 - (36 : Int) * 5040830206232774005000) * (630103775779096750625 : Int) = (794366665126495823603 : Int) * 5040830206232774005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G037082X - pinnedEdge 7) = N3.frac (794366665126495823603) (630103775779096750625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082P07U = N3.frac (794366665126495823603) (630103775779096750625) := rfl
  have hInt9 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (794366665126495823603 : Int) * 630103775779096750625 = (794366665126495823603 : Int) * 630103775779096750625 := rfl
  have hBridge12 : (q11EdgeS002G037082X - pinnedEdge 7) = q11EdgeS002G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082P07LogArgument_exact : q11EdgeS002G037082P07U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082P07LogArgument := by
  have hBridge1 : q11EdgeS002G037082P07U = N3.frac (794366665126495823603) (630103775779096750625) := rfl
  have hInt2 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (794366665126495823603 : Int) * (794366665126495823603 : Int) * (397030768251074232925083965584433437890625 : Int) = (631018398664190356079887981379001291901609 : Int) * 630103775779096750625 * 630103775779096750625 := rfl
  have hBridge6 : (q11EdgeS002G037082P07U * q11EdgeS002G037082P07U) = N3.frac (631018398664190356079887981379001291901609) (397030768251074232925083965584433437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07U ^ 2) = (q11EdgeS002G037082P07U * q11EdgeS002G037082P07U) := pow_two q11EdgeS002G037082P07U
  have hBridge8 : (q11EdgeS002G037082P07U ^ 2) = N3.frac (631018398664190356079887981379001291901609) (397030768251074232925083965584433437890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((631018398664190356079887981379001291901609 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 397030768251074232925083965584433437890625) * (397030768251074232925083965584433437890625 : Int) = (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082P07U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082P07LogArgument = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := rfl
  have hInt23 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 = (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 := rfl
  have hBridge26 : ((q11EdgeS002G037082P07U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082P07AtanArgument_exact : q11EdgeS002G037082P07U / q11EdgeS002G037082Y = q11EdgeS002G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G037082P07U = N3.frac (794366665126495823603) (630103775779096750625) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (794366665126495823603 : Int) * 1008166041246554801 * (129336553618750000000 : Int) = (794366665126495823603 : Int) * 630103775779096750625 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082P07U / q11EdgeS002G037082Y) = N3.frac (794366665126495823603) (129336553618750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082P07AtanArgument = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hInt10 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794366665126495823603 : Int) * 129336553618750000000 = (794366665126495823603 : Int) * 129336553618750000000 := rfl
  have hBridge13 : (q11EdgeS002G037082P07U / q11EdgeS002G037082Y) = q11EdgeS002G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082P07LogK : Int := 1
def q11EdgeS002G037082P07LogDown : Rat := ((224228413977 : Rat) / 274877906944)
def q11EdgeS002G037082P07LogUp : Rat := ((896913655909 : Rat) / 1099511627776)
def q11EdgeS002G037082P07LogY : Rat := ((-50649492967 : Rat) / 499106320921)
theorem q11EdgeS002G037082P07LogK_exact : logRed q11EdgeS002G037082P07LogArgument = q11EdgeS002G037082P07LogK := by
  have hBridge1 : q11EdgeS002G037082P07LogArgument = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := rfl
  have hInt2 : (397030768251074232925083965584433437890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (60783038989197678102786462891790194699664 : Int) * 647746342766166149800239543879001291901609 + (-99166095818971966982571732480706446637135 : Int) * 397030768251074232925083965584433437890625 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082P07LogArgument.num = (647746342766166149800239543879001291901609 : Int) ∧ q11EdgeS002G037082P07LogArgument.den = (397030768251074232925083965584433437890625 : Nat) := N3.canonical hInt2 (60783038989197678102786462891790194699664) (-99166095818971966982571732480706446637135) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 647746342766166149800239543879001291901609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (647746342766166149800239543879001291901609 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 647746342766166149800239543879001291901609 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 397030768251074232925083965584433437890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (397030768251074232925083965584433437890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 397030768251074232925083965584433437890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (647746342766166149800239543879001291901609 : Int) * 1 * (397030768251074232925083965584433437890625 : Int) = (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082P07LogArgument / pow2z (0 : Int)) = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (397030768251074232925083965584433437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397030768251074232925083965584433437890624 rfl
  have hInt41 : (4 : Int) * 397030768251074232925083965584433437890625 < (647746342766166149800239543879001291901609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355115955294201517700382769299270124142326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 647746342766166149800239543879001291901609 : Int) - (Nat.log2 397030768251074232925083965584433437890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G037082P07LogDown_exact : rdn (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK) = q11EdgeS002G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogArgument = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := rfl
  have hInt10 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794061536502148465850167931168866875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647746342766166149800239543879001291901609 : Int) * 1 * (794061536502148465850167931168866875781250 : Int) = (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK) = N3.frac (647746342766166149800239543879001291901609) (794061536502148465850167931168866875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794061536502148465850167931168866875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (896913655908 : Int) * 794061536502148465850167931168866875781250 ≤ (647746342766166149800239543879001291901609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712414903464429624715194377221996845366584 rfl
  have hInt18 : (647746342766166149800239543879001291901609 : Int) * 1099511627776 < ((896913655908 : Int)+1) * 794061536502148465850167931168866875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81646633037718841134973553946870030414665 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK)) = N3.frac (896913655908) 1099511627776 := root129_rdn_cert (896913655908 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P07LogDown = N3.frac (224228413977) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896913655908 : Int) * 274877906944 = (224228413977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK)) = q11EdgeS002G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P07LogUp_exact : rup (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK) = q11EdgeS002G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogArgument = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := rfl
  have hInt10 : (397030768251074232925083965584433437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (794061536502148465850167931168866875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (647746342766166149800239543879001291901609 : Int) * 1 * (794061536502148465850167931168866875781250 : Int) = (647746342766166149800239543879001291901609 : Int) * 397030768251074232925083965584433437890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK) = N3.frac (647746342766166149800239543879001291901609) (794061536502148465850167931168866875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (794061536502148465850167931168866875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((896913655909 : Int)-1) * 794061536502148465850167931168866875781250 < (647746342766166149800239543879001291901609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712414903464429624715194377221996845366583 rfl
  have hInt18 : (647746342766166149800239543879001291901609 : Int) * 1099511627776 ≤ (896913655909 : Int) * 794061536502148465850167931168866875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81646633037718841134973553946870030414666 rfl
  have hBridge19 : (rup (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK)) = N3.frac (896913655909) 1099511627776 := root129_rup_cert (896913655909 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082P07LogUp = N3.frac (896913655909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (896913655909 : Int) * 1099511627776 = (896913655909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082P07LogArgument / pow2z q11EdgeS002G037082P07LogK)) = q11EdgeS002G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082P07LogY_exact : logCoordinate q11EdgeS002G037082P07LogDown = q11EdgeS002G037082P07LogY := by
  have hBridge1 : q11EdgeS002G037082P07LogDown = N3.frac (224228413977) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((224228413977 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-50649492967 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082P07LogDown - (1 : Rat)) = N3.frac (-50649492967) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((224228413977 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (499106320921 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082P07LogDown + (1 : Rat)) = N3.frac (499106320921) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50649492967 : Int) * 274877906944 * (499106320921 : Int) = (-50649492967 : Int) * 274877906944 * (499106320921 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082P07LogDown - (1 : Rat)) / (q11EdgeS002G037082P07LogDown + (1 : Rat))) = N3.frac (-50649492967) (499106320921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082P07LogDown = ((q11EdgeS002G037082P07LogDown - (1 : Rat)) / (q11EdgeS002G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082P07LogDown = N3.frac (-50649492967) (499106320921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt23 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50649492967 : Int) * 499106320921 = (-50649492967 : Int) * 499106320921 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082P07LogDown = q11EdgeS002G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082P07LogH0 : Rat := ((3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948 : Rat) / 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465)
def q11EdgeS002G037082P07LogH1 : Rat := ((4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747 : Rat) / 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865)
def q11EdgeS002G037082P07LogH2 : Rat := ((10791956976143941975674124342715109326231070064096764945950351718856037728 : Rat) / 53562601103357235123370133950409138948020960258823484776082026245945970265)
def q11EdgeS002G037082P07LogH3 : Rat := ((6193002977353118860633940985588154270146203321615 : Rat) / 43003669419771051374552773602957661346762723738133)
def q11EdgeS002G037082P07LogH4 : Rat := ((2763266655656586307338452 : Rat) / 24661604838746327986535859)
def q11EdgeS002G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P07LogP1 : Rat := ((2565371137814182463089 : Rat) / 249107119583296242288241)
def q11EdgeS002G037082P07LogP2 : Rat := ((6581129074730033151783070007587670847421921 : Rat) / 62054357027086654220133872442940348263726874081)
def q11EdgeS002G037082P07LogP3 : Rat := ((16883038582542182994607757821957147520020378764156756545391973969 : Rat) / 15458182136611034667639288297376374876773725904422362128739401513981521)
def q11EdgeS002G037082P07LogP4 : Rat := ((43311259898256982276899782338527565367620085627834193306760258243756492752052191330241 : Rat) / 3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561)
def q11EdgeS002G037082P07LogP5 : Rat := ((111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449 : Rat) / 959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201)
def q11EdgeS002G037082P07LogP6 : Rat := ((285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961 : Rat) / 238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441)
theorem q11EdgeS002G037082P07LogH6_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 6 0 = q11EdgeS002G037082P07LogH6 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082P07LogH5_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 5 1 = q11EdgeS002G037082P07LogH5 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 249107119583296242288241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH6)) = q11EdgeS002G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 5 0 q11EdgeS002G037082P07LogH6 q11EdgeS002G037082P07LogH5 q11EdgeS002G037082P07LogH6_exact hBridge32
theorem q11EdgeS002G037082P07LogH4_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 4 2 = q11EdgeS002G037082P07LogH4 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH4 = N3.frac (2763266655656586307338452) (24661604838746327986535859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2740178315416258665170651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (1 : Int) * (2740178315416258665170651 : Int) = (2565371137814182463089 : Int) * 249107119583296242288241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH5) = N3.frac (2565371137814182463089) (2740178315416258665170651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2740178315416258665170651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24661604838746327986535859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2740178315416258665170651 + (2565371137814182463089 : Int) * 9) * (24661604838746327986535859 : Int) = (2763266655656586307338452 : Int) * 9 * 2740178315416258665170651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH5)) = N3.frac (2763266655656586307338452) (24661604838746327986535859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24661604838746327986535859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24661604838746327986535859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2763266655656586307338452 : Int) * 24661604838746327986535859 = (2763266655656586307338452 : Int) * 24661604838746327986535859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH5)) = q11EdgeS002G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 4 1 q11EdgeS002G037082P07LogH5 q11EdgeS002G037082P07LogH4 q11EdgeS002G037082P07LogH5_exact hBridge32
theorem q11EdgeS002G037082P07LogH3_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 3 3 = q11EdgeS002G037082P07LogH3 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH3 = N3.frac (6193002977353118860633940985588154270146203321615) (43003669419771051374552773602957661346762723738133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH4 = N3.frac (2763266655656586307338452) (24661604838746327986535859) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24661604838746327986535859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6143381345681578767793253371851094478108960534019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (2763266655656586307338452 : Int) * (6143381345681578767793253371851094478108960534019 : Int) = (7088804524505727548669659105294256005320398228 : Int) * 249107119583296242288241 * 24661604838746327986535859 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH4) = N3.frac (7088804524505727548669659105294256005320398228) (6143381345681578767793253371851094478108960534019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6143381345681578767793253371851094478108960534019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43003669419771051374552773602957661346762723738133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6143381345681578767793253371851094478108960534019 + (7088804524505727548669659105294256005320398228 : Int) * 7) * (43003669419771051374552773602957661346762723738133 : Int) = (6193002977353118860633940985588154270146203321615 : Int) * 7 * 6143381345681578767793253371851094478108960534019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH4)) = N3.frac (6193002977353118860633940985588154270146203321615) (43003669419771051374552773602957661346762723738133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43003669419771051374552773602957661346762723738133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43003669419771051374552773602957661346762723738133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6193002977353118860633940985588154270146203321615 : Int) * 43003669419771051374552773602957661346762723738133 = (6193002977353118860633940985588154270146203321615 : Int) * 43003669419771051374552773602957661346762723738133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH4)) = q11EdgeS002G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 3 2 q11EdgeS002G037082P07LogH4 q11EdgeS002G037082P07LogH3 q11EdgeS002G037082P07LogH4_exact hBridge32
theorem q11EdgeS002G037082P07LogH2_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 2 4 = q11EdgeS002G037082P07LogH2 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH2 = N3.frac (10791956976143941975674124342715109326231070064096764945950351718856037728) (53562601103357235123370133950409138948020960258823484776082026245945970265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH3 = N3.frac (6193002977353118860633940985588154270146203321615) (43003669419771051374552773602957661346762723738133) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43003669419771051374552773602957661346762723738133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10712520220671447024674026790081827789604192051764696955216405249189194053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (6193002977353118860633940985588154270146203321615 : Int) * (10712520220671447024674026790081827789604192051764696955216405249189194053 : Int) = (15887351094498990200019510526656307325375602466413598146789293933368735 : Int) * 249107119583296242288241 * 43003669419771051374552773602957661346762723738133 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH3) = N3.frac (15887351094498990200019510526656307325375602466413598146789293933368735) (10712520220671447024674026790081827789604192051764696955216405249189194053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10712520220671447024674026790081827789604192051764696955216405249189194053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53562601103357235123370133950409138948020960258823484776082026245945970265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10712520220671447024674026790081827789604192051764696955216405249189194053 + (15887351094498990200019510526656307325375602466413598146789293933368735 : Int) * 5) * (53562601103357235123370133950409138948020960258823484776082026245945970265 : Int) = (10791956976143941975674124342715109326231070064096764945950351718856037728 : Int) * 5 * 10712520220671447024674026790081827789604192051764696955216405249189194053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH3)) = N3.frac (10791956976143941975674124342715109326231070064096764945950351718856037728) (53562601103357235123370133950409138948020960258823484776082026245945970265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53562601103357235123370133950409138948020960258823484776082026245945970265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53562601103357235123370133950409138948020960258823484776082026245945970265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10791956976143941975674124342715109326231070064096764945950351718856037728 : Int) * 53562601103357235123370133950409138948020960258823484776082026245945970265 = (10791956976143941975674124342715109326231070064096764945950351718856037728 : Int) * 53562601103357235123370133950409138948020960258823484776082026245945970265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH3)) = q11EdgeS002G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 2 3 q11EdgeS002G037082P07LogH3 q11EdgeS002G037082P07LogH2 q11EdgeS002G037082P07LogH3_exact hBridge32
theorem q11EdgeS002G037082P07LogH1_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 1 5 = q11EdgeS002G037082P07LogH1 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH1 = N3.frac (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747) (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH2 = N3.frac (10791956976143941975674124342715109326231070064096764945950351718856037728) (53562601103357235123370133950409138948020960258823484776082026245945970265) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53562601103357235123370133950409138948020960258823484776082026245945970265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (10791956976143941975674124342715109326231070064096764945950351718856037728 : Int) * (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) = (27685374947132088414184545797710693157867745020105308629360834524282149163958330378782151421792 : Int) * 249107119583296242288241 * 53562601103357235123370133950409138948020960258823484776082026245945970265 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH2) = N3.frac (27685374947132088414184545797710693157867745020105308629360834524282149163958330378782151421792) (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 + (27685374947132088414184545797710693157867745020105308629360834524282149163958330378782151421792 : Int) * 3) * (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) = (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747 : Int) * 3 * 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH2)) = N3.frac (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747) (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747 : Int) * 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 = (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747 : Int) * 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH2)) = q11EdgeS002G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 1 4 q11EdgeS002G037082P07LogH2 q11EdgeS002G037082P07LogH1 q11EdgeS002G037082P07LogH2_exact hBridge32
theorem q11EdgeS002G037082P07LogH0_exact : hsum (q11EdgeS002G037082P07LogY ^ 2) 0 6 = q11EdgeS002G037082P07LogH0 := by
  have hBridge1 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt2 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge6 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge8 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082P07LogH0 = N3.frac (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948) (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082P07LogH1 = N3.frac (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747) (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865) := rfl
  have hInt19 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2565371137814182463089 : Int) * (4475293801029267428467721270676213290530463762528556207905943928859743332738001014637434333139747 : Int) * (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) = (11480789550399209283214246322240852469272923361102790779609038041889009869876806603892559914377236968941552391306298483 : Int) * 249107119583296242288241 * 13342825278246406020160610174635507792117788052525352697829749283006383550722128052775956545153865 := rfl
  have hBridge23 : ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH1) = N3.frac (11480789550399209283214246322240852469272923361102790779609038041889009869876806603892559914377236968941552391306298483) (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 + (11480789550399209283214246322240852469272923361102790779609038041889009869876806603892559914377236968941552391306298483 : Int) * 1) * (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) = (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948 : Int) * 1 * 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH1)) = N3.frac (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948) (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948 : Int) * 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 = (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948 : Int) * 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082P07LogY ^ 2) * q11EdgeS002G037082P07LogH1)) = q11EdgeS002G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 0 5 q11EdgeS002G037082P07LogH1 q11EdgeS002G037082P07LogH0 q11EdgeS002G037082P07LogH1_exact hBridge32
theorem q11EdgeS002G037082P07LogP0_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P07LogP0 := by
  have hBridge1 : q11EdgeS002G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082P07LogP1_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P07LogP1 := by
  have hBridge1 : q11EdgeS002G037082P07LogP1 = N3.frac (2565371137814182463089) (249107119583296242288241) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2565371137814182463089 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 1 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP0 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2565371137814182463089 : Int) * 249107119583296242288241 = (2565371137814182463089 : Int) * 249107119583296242288241 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP0 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 0 q11EdgeS002G037082P07LogP0 q11EdgeS002G037082P07LogP1 q11EdgeS002G037082P07LogP0_exact hBridge19
theorem q11EdgeS002G037082P07LogP2_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P07LogP2 := by
  have hBridge1 : q11EdgeS002G037082P07LogP2 = N3.frac (6581129074730033151783070007587670847421921) (62054357027086654220133872442940348263726874081) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP1 = N3.frac (2565371137814182463089) (249107119583296242288241) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62054357027086654220133872442940348263726874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2565371137814182463089 : Int) * (2565371137814182463089 : Int) * (62054357027086654220133872442940348263726874081 : Int) = (6581129074730033151783070007587670847421921 : Int) * 249107119583296242288241 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP1 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (6581129074730033151783070007587670847421921) (62054357027086654220133872442940348263726874081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62054357027086654220133872442940348263726874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62054357027086654220133872442940348263726874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6581129074730033151783070007587670847421921 : Int) * 62054357027086654220133872442940348263726874081 = (6581129074730033151783070007587670847421921 : Int) * 62054357027086654220133872442940348263726874081 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP1 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 1 q11EdgeS002G037082P07LogP1 q11EdgeS002G037082P07LogP2 q11EdgeS002G037082P07LogP1_exact hBridge19
theorem q11EdgeS002G037082P07LogP3_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P07LogP3 := by
  have hBridge1 : q11EdgeS002G037082P07LogP3 = N3.frac (16883038582542182994607757821957147520020378764156756545391973969) (15458182136611034667639288297376374876773725904422362128739401513981521) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP2 = N3.frac (6581129074730033151783070007587670847421921) (62054357027086654220133872442940348263726874081) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (62054357027086654220133872442940348263726874081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15458182136611034667639288297376374876773725904422362128739401513981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6581129074730033151783070007587670847421921 : Int) * (2565371137814182463089 : Int) * (15458182136611034667639288297376374876773725904422362128739401513981521 : Int) = (16883038582542182994607757821957147520020378764156756545391973969 : Int) * 62054357027086654220133872442940348263726874081 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP2 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (16883038582542182994607757821957147520020378764156756545391973969) (15458182136611034667639288297376374876773725904422362128739401513981521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15458182136611034667639288297376374876773725904422362128739401513981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15458182136611034667639288297376374876773725904422362128739401513981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16883038582542182994607757821957147520020378764156756545391973969 : Int) * 15458182136611034667639288297376374876773725904422362128739401513981521 = (16883038582542182994607757821957147520020378764156756545391973969 : Int) * 15458182136611034667639288297376374876773725904422362128739401513981521 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP2 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 2 q11EdgeS002G037082P07LogP2 q11EdgeS002G037082P07LogP3 q11EdgeS002G037082P07LogP2_exact hBridge19
theorem q11EdgeS002G037082P07LogP4_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P07LogP4 := by
  have hBridge1 : q11EdgeS002G037082P07LogP4 = N3.frac (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241) (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP3 = N3.frac (16883038582542182994607757821957147520020378764156756545391973969) (15458182136611034667639288297376374876773725904422362128739401513981521) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (15458182136611034667639288297376374876773725904422362128739401513981521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16883038582542182994607757821957147520020378764156756545391973969 : Int) * (2565371137814182463089 : Int) * (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 : Int) = (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241 : Int) * 15458182136611034667639288297376374876773725904422362128739401513981521 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP3 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241) (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241 : Int) * 3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 = (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241 : Int) * 3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP3 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 3 q11EdgeS002G037082P07LogP3 q11EdgeS002G037082P07LogP4 q11EdgeS002G037082P07LogP3_exact hBridge19
theorem q11EdgeS002G037082P07LogP5_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P07LogP5 := by
  have hBridge1 : q11EdgeS002G037082P07LogP5 = N3.frac (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449) (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP4 = N3.frac (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241) (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43311259898256982276899782338527565367620085627834193306760258243756492752052191330241 : Int) * (2565371137814182463089 : Int) * (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 : Int) = (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449 : Int) * 3850743226045138822557174653574461123266316898275715064308729951805594098332504488535629594561 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP4 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449) (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449 : Int) * 959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 = (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449 : Int) * 959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP4 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 4 q11EdgeS002G037082P07LogP4 q11EdgeS002G037082P07LogP5 q11EdgeS002G037082P07LogP4_exact hBridge19
theorem q11EdgeS002G037082P07LogP6_exact : (q11EdgeS002G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P07LogP6 := by
  have hBridge1 : q11EdgeS002G037082P07LogP6 = N3.frac (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961) (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441) := rfl
  have hBridge2 : q11EdgeS002G037082P07LogP5 = N3.frac (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449) (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201) := rfl
  have hBridge3 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hInt4 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge8 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge10 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge9.trans hBridge8
  have hInt11 : (959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111109456085357287205329944820939463484163715643645738413300485960192641774183767781003725950752508791974449 : Int) * (2565371137814182463089 : Int) * (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 : Int) = (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961 : Int) * 959247553294994349811298066516138727314713691967777107911574770793261288451469679366803800260653031650413349727857201 * 249107119583296242288241 := rfl
  have hBridge15 : (q11EdgeS002G037082P07LogP5 * (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961) (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961 : Int) * 238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 = (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961 : Int) * 238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 := rfl
  have hBridge19 : (q11EdgeS002G037082P07LogP5 * (q11EdgeS002G037082P07LogY ^ 2)) = q11EdgeS002G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07LogY ^ 2) 5 q11EdgeS002G037082P07LogP5 q11EdgeS002G037082P07LogP6 q11EdgeS002G037082P07LogP5_exact hBridge19
def q11EdgeS002G037082P07LogPositive : QI := ⟨((134548720525 : Rat) / 274877906944), ((269097441051 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P07LogPositive_exact : logPos q11EdgeS002G037082P07LogArgument q11EdgeS002G037082P07LogK = q11EdgeS002G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082P07LogArgument q11EdgeS002G037082P07LogK q11EdgeS002G037082P07LogDown q11EdgeS002G037082P07LogUp q11EdgeS002G037082P07LogY q11EdgeS002G037082P07LogH0 q11EdgeS002G037082P07LogP6 q11EdgeS002G037082P07LogPositive
    q11EdgeS002G037082P07LogDown_exact q11EdgeS002G037082P07LogUp_exact q11EdgeS002G037082P07LogY_exact q11EdgeS002G037082P07LogH0_exact q11EdgeS002G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07LogDown = N3.frac (224228413977) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G037082P07LogUp = N3.frac (896913655909) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082P07LogY = N3.frac (-50649492967) (499106320921) := rfl
  have hBridge7 : q11EdgeS002G037082P07LogH0 = N3.frac (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948) (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465) := rfl
  have hBridge8 : q11EdgeS002G037082P07LogP6 = N3.frac (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961) (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (224228413977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224228413976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (499106320921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499106320920 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50649492967 : Int) * 1 < (0 : Int) * 499106320921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50649492966 rfl
  have hBridge16 : q11EdgeS002G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082P07LogY) = N3.frac (50649492967) (499106320921) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50649492967) (499106320921))
  have hInt18 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50649492967 : Int) * (3335273561717554631379362046800661542614755866029450469693215618840539374354219245609867727817539991637623809198331499948 : Int) * (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) = (-168929914807234323742487275498376831653613448026880645779601371134078451735840607847293041105894762065691065936582641214750786865716 : Int) * 499106320921 * 3323792772167155422096147800478420690145482942668347678913606580798650364484342439005975167903162754668682256807025201465 := rfl
  have hBridge22 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0) = N3.frac (-168929914807234323742487275498376831653613448026880645779601371134078451735840607847293041105894762065691065936582641214750786865716) (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168929914807234323742487275498376831653613448026880645779601371134078451735840607847293041105894762065691065936582641214750786865716 : Int) * (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) = (-337859829614468647484974550996753663307226896053761291559202742268156903471681215694586082211789524131382131873165282429501573731432 : Int) * 1 * 1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) = N3.frac (-337859829614468647484974550996753663307226896053761291559202742268156903471681215694586082211789524131382131873165282429501573731432) (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119264148047022590562420282252786630070691669490222092201292883627135586080789066960217568236481064370332263890213418986011548689915988451121776292159161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50649492967 : Int) * (285036991779607963557228108928871452609780004137382742526598931883431106504221817883936270427978383024540014627374397802373612961 : Int) * (119264148047022590562420282252786630070691669490222092201292883627135586080789066960217568236481064370332263890213418986011548689915988451121776292159161 : Int) = (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 499106320921 * 238955394968640492863930050665571723090383052099959986916674859330328737647634475128958929317324393866774712728369996523351541394845929473441 := rfl
  have hBridge32 : ((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) = N3.frac (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287) (119264148047022590562420282252786630070691669490222092201292883627135586080789066960217568236481064370332263890213418986011548689915988451121776292159161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (499106320921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50649492967 : Int) * (-50649492967 : Int) * (249107119583296242288241 : Int) = (2565371137814182463089 : Int) * 499106320921 * 499106320921 := rfl
  have hBridge37 : (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) = N3.frac (2565371137814182463089) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082P07LogY ^ 2) = (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogY) := pow_two q11EdgeS002G037082P07LogY
  have hBridge39 : (q11EdgeS002G037082P07LogY ^ 2) = N3.frac (2565371137814182463089) (249107119583296242288241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 249107119583296242288241 - (2565371137814182463089 : Int) * 1) * (249107119583296242288241 : Int) = (246541748445482059825152 : Int) * 1 * 249107119583296242288241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2)) = N3.frac (246541748445482059825152) (249107119583296242288241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (119264148047022590562420282252786630070691669490222092201292883627135586080789066960217568236481064370332263890213418986011548689915988451121776292159161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (249107119583296242288241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (118035934242103522981316336439074295712822057801371087164557611460490736986555376656053962492660281423691151419956506740218658518537162102316005842747392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (246541748445482059825152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 249107119583296242288241 * (118035934242103522981316336439074295712822057801371087164557611460490736986555376656053962492660281423691151419956506740218658518537162102316005842747392 : Int) = (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 119264148047022590562420282252786630070691669490222092201292883627135586080789066960217568236481064370332263890213418986011548689915988451121776292159161 * (246541748445482059825152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))) = N3.frac (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287) (118035934242103522981316336439074295712822057801371087164557611460490736986555376656053962492660281423691151419956506740218658518537162102316005842747392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (118035934242103522981316336439074295712822057801371087164557611460490736986555376656053962492660281423691151419956506740218658518537162102316005842747392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * (59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 : Int) = (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 1 * 118035934242103522981316336439074295712822057801371087164557611460490736986555376656053962492660281423691151419956506740218658518537162102316005842747392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2)))) = N3.frac (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287) (59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((896913655909 : Int) * 274877906944 - (224228413977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (896913655908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (224228413977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (896913655908 : Int) = (1 : Int) * 1099511627776 * (224228413977 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) / q11EdgeS002G037082P07LogDown) = N3.frac (1) (896913655908) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337859829614468647484974550996753663307226896053761291559202742268156903471681215694586082211789524131382131873165282429501573731432 : Int) * 59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 - (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265) * (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) = (-13882758853790634589367568707178071152990218916092594211535616531833073806277823470021300078559818217403688847188560883401205981226193155867025762412569429 : Int) * 1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 * 59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) = N3.frac (-13882758853790634589367568707178071152990218916092594211535616531833073806277823470021300078559818217403688847188560883401205981226193155867025762412569429) (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13882758853790634589367568707178071152990218916092594211535616531833073806277823470021300078559818217403688847188560883401205981226193155867025762412569429 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) * (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Int) = (3182043072982608455022898015433528280561583478372637739792335574545528384209126714327486360698606437744771122005994472976266597464999830341603709688124561922609526582971 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogK : Rat) * L2.lo)) = N3.frac (3182043072982608455022898015433528280561583478372637739792335574545528384209126714327486360698606437744771122005994472976266597464999830341603709688124561922609526582971) (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337859829614468647484974550996753663307226896053761291559202742268156903471681215694586082211789524131382131873165282429501573731432 : Int) * 59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 + (14436979110476090364209017405207584542206126114973598119388144410859555892714610920720384951318101191029471659279276687167182565574549545287 : Int) * 1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265) * (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) = (-13882758853757285167622368938436748322784189395800098060210027520177287192688737895909129327332954128166144033437282803868270852078836964140548552962956459 : Int) * 1658925982020160510756405158623430914310997711761959780700659990749628705299995838042176110388032808482561717494105656969724969349265 * 59017967121051761490658168219537147856411028900685543582278805730245368493277688328026981246330140711845575709978253370109329259268581051158002921373696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) = N3.frac (-13882758853757285167622368938436748322784189395800098060210027520177287192688737895909129327332954128166144033437282803868270852078836964140548552962956459) (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (896913655908 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13882758853757285167622368938436748322784189395800098060210027520177287192688737895909129327332954128166144033437282803868270852078836964140548552962956459 : Int) * 896913655908 + (1 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) * (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) = (-13882758853681284817336915355435474548076847228799766182395110701030869415345961172566128751404130031496393774427068041596923920137998956615538466812157099 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 * 896913655908 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) / q11EdgeS002G037082P07LogDown)) = N3.frac (-13882758853681284817336915355435474548076847228799766182395110701030869415345961172566128751404130031496393774427068041596923920137998956615538466812157099) (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13882758853681284817336915355435474548076847228799766182395110701030869415345961172566128751404130031496393774427068041596923920137998956615538466812157099 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880) * (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Int) = (3182043072993036861938450069244354714643145699097353300220445751507665243508728681001681147510952315957334277762086940696914762312680788316415604190274863008471447261509 : Int) * 68165752024814784521710184293565405774154738380291802837532020618433400609735730018871163339511312522181639945024882642476275294455211114087493374186618880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) / q11EdgeS002G037082P07LogDown)) + ((q11EdgeS002G037082P07LogK : Rat) * L2.hi)) = N3.frac (3182043072993036861938450069244354714643145699097353300220445751507665243508728681001681147510952315957334277762086940696914762312680788316415604190274863008471447261509) (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (538194882100 : Int) * 6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 ≤ (3182043072982608455022898015433528280561583478372637739792335574545528384209126714327486360698606437744771122005994472976266597464999830341603709688124561922609526582971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1526831769454406061597608325811280825100242477739012377677058984159243890875786635171399241255111483319797961772821653389724036157780712544771131375308710887187332202496 rfl
  have hInt115 : (3182043072982608455022898015433528280561583478372637739792335574545528384209126714327486360698606437744771122005994472976266597464999830341603709688124561922609526582971 : Int) * 1099511627776 < ((538194882100 : Int)+1) * 6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4973960927003913079953427011023188567118799192134397164171316395253731478552440791249877169754802201733230139673795725081295259959545176478770640912691289112812667797503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogK : Rat) * L2.lo))) = N3.frac (538194882100) 1099511627776 := root129_rdn_cert (538194882100 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((538194882102 : Int)-1) * 6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 < (3182043072993036861938450069244354714643145699097353300220445751507665243508728681001681147510952315957334277762086940696914762312680788316415604190274863008471447261509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6492193735825220975248289497804852290938609048773114934939196492539910168282374310885837636864766516851423073028804452379577941644929354986892038211849456120298140073983 rfl
  have hInt119 : (3182043072993036861938450069244354714643145699097353300220445751507665243508728681001681147510952315957334277762086940696914762312680788316415604190274863008471447261509 : Int) * 1099511627776 ≤ (538194882102 : Int) * 6500792696458319141551035336834469392219041669873409541848375379412975369428227426421276411009913685053028101446617378471019296117325889023541772288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8598960633098166302745839029617101280432621100294606909178886873065201145853115535438774145147168201605028417812926091441354472396534036649734076150543879701859926016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) / q11EdgeS002G037082P07LogDown)) + ((q11EdgeS002G037082P07LogK : Rat) * L2.hi))) = N3.frac (538194882102) 1099511627776 := root129_rup_cert (538194882102 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082P07LogPositive.lo = N3.frac (134548720525) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G037082P07LogPositive.hi = N3.frac (269097441051) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (538194882100 : Int) * 274877906944 = (134548720525 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogK : Rat) * L2.lo))) = q11EdgeS002G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (538194882102 : Int) * 549755813888 = (269097441051 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082P07LogY * q11EdgeS002G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082P07LogY) * q11EdgeS002G037082P07LogP6) / ((1 : Rat) - (q11EdgeS002G037082P07LogY ^ 2))))) + ((q11EdgeS002G037082P07LogUp - q11EdgeS002G037082P07LogDown) / q11EdgeS002G037082P07LogDown)) + ((q11EdgeS002G037082P07LogK : Rat) * L2.hi))) = q11EdgeS002G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082P07LogValue : QI := ⟨((134548720525 : Rat) / 274877906944), ((269097441051 : Rat) / 549755813888)⟩
theorem q11EdgeS002G037082P07LogValue_exact : logI q11EdgeS002G037082P07LogArgument = q11EdgeS002G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082P07LogArgument q11EdgeS002G037082P07LogK q11EdgeS002G037082P07LogPositive q11EdgeS002G037082P07LogValue q11EdgeS002G037082P07LogK_exact q11EdgeS002G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07LogArgument = N3.frac (647746342766166149800239543879001291901609) (397030768251074232925083965584433437890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (397030768251074232925083965584433437890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397030768251074232925083965584433437890624 rfl
  have hInt7 : (0 : Int) * 397030768251074232925083965584433437890625 < (647746342766166149800239543879001291901609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647746342766166149800239543879001291901608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P07LogPositive.lo = N3.frac (134548720525) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G037082P07LogPositive.hi = N3.frac (269097441051) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G037082P07LogValue.lo = N3.frac (134548720525) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G037082P07LogValue.hi = N3.frac (269097441051) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (134548720525 : Int) * 274877906944 = (134548720525 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G037082P07LogPositive.lo = q11EdgeS002G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269097441051 : Int) * 549755813888 = (269097441051 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G037082P07LogPositive.hi = q11EdgeS002G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082P07AtanMagnitude : Rat := ((794366665126495823603 : Rat) / 129336553618750000000)
def q11EdgeS002G037082P07AtanReduced : Rat := ((129336553618750000000 : Rat) / 794366665126495823603)
def q11EdgeS002G037082P07AtanRatio : Rat := ((-16295320626558577859 : Rat) / 194517836124984311436)
def q11EdgeS002G037082P07AtanDown : Rat := ((-92109262905 : Rat) / 1099511627776)
def q11EdgeS002G037082P07AtanUp : Rat := ((-11513657863 : Rat) / 137438953472)
def q11EdgeS002G037082P07AtanIndex : Nat := 1
theorem q11EdgeS002G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082P07AtanArgument = q11EdgeS002G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082P07AtanArgument = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129336553618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129336553618749999999 rfl
  have hInt5 : (0 : Int) * 129336553618750000000 ≤ (794366665126495823603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794366665126495823603 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082P07AtanMagnitude = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hInt8 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794366665126495823603 : Int) * 129336553618750000000 = (794366665126495823603 : Int) * 129336553618750000000 := rfl
  have hBridge11 : q11EdgeS002G037082P07AtanArgument = q11EdgeS002G037082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082P07AtanMagnitude = q11EdgeS002G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G037082P07AtanMagnitude = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (129336553618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129336553618749999999 rfl
  have hInt5 : (1 : Int) * 129336553618750000000 < (794366665126495823603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665030111507745823602 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (129336553618750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 129336553618750000000 * (794366665126495823603 : Int) = (129336553618750000000 : Int) * 1 * (794366665126495823603 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082P07AtanMagnitude) = N3.frac (129336553618750000000) (794366665126495823603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082P07AtanReduced = N3.frac (129336553618750000000) (794366665126495823603) := rfl
  have hInt14 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (129336553618750000000 : Int) * 794366665126495823603 = (129336553618750000000 : Int) * 794366665126495823603 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082P07AtanMagnitude) = q11EdgeS002G037082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082P07AtanIndex_exact : atIdx q11EdgeS002G037082P07AtanReduced = q11EdgeS002G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G037082P07AtanReduced = N3.frac (129336553618750000000) (794366665126495823603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (794366665126495823603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794366665126495823602 rfl
  have hInt12 : (1 : Int) * 794366665126495823603 ≤ (129336553618750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240325763823504176397 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G037082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (794366665126495823603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794366665126495823602 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (129336553618750000000 : Int) * 8 < (3 : Int) * 794366665126495823603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1348407566429487470808 rfl
  have hBridge25 : q11EdgeS002G037082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G037082P07AtanIndex]
theorem q11EdgeS002G037082P07AtanRatio_exact : (q11EdgeS002G037082P07AtanReduced - (q11EdgeS002G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082P07AtanReduced * ((q11EdgeS002G037082P07AtanIndex : Rat) / 4)) = q11EdgeS002G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G037082P07AtanReduced = N3.frac (129336553618750000000) (794366665126495823603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G037082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G037082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G037082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3177466660505983294412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((129336553618750000000 : Int) * 4 - (1 : Int) * 794366665126495823603) * (3177466660505983294412 : Int) = (-277020450651495823603 : Int) * 794366665126495823603 * 4 := rfl
  have hBridge16 : (q11EdgeS002G037082P07AtanReduced - ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-277020450651495823603) (3177466660505983294412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129336553618750000000 : Int) * (1 : Int) * (794366665126495823603 : Int) = (32334138404687500000 : Int) * 794366665126495823603 * 4 := rfl
  have hBridge22 : (q11EdgeS002G037082P07AtanReduced * ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (32334138404687500000) (794366665126495823603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 794366665126495823603 + (32334138404687500000 : Int) * 1) * (794366665126495823603 : Int) = (826700803531183323603 : Int) * 1 * 794366665126495823603 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082P07AtanReduced * ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (826700803531183323603) (794366665126495823603) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3177466660505983294412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (794366665126495823603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194517836124984311436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (826700803531183323603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-277020450651495823603 : Int) * 794366665126495823603 * (194517836124984311436 : Int) = (-16295320626558577859 : Int) * 3177466660505983294412 * (826700803531183323603 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082P07AtanReduced - ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P07AtanReduced * ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-16295320626558577859) (194517836124984311436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082P07AtanRatio = N3.frac (-16295320626558577859) (194517836124984311436) := rfl
  have hInt35 : (194517836124984311436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (194517836124984311436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-16295320626558577859 : Int) * 194517836124984311436 = (-16295320626558577859 : Int) * 194517836124984311436 := rfl
  have hBridge38 : ((q11EdgeS002G037082P07AtanReduced - ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082P07AtanReduced * ((q11EdgeS002G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082P07AtanDown_exact : rdn q11EdgeS002G037082P07AtanRatio = q11EdgeS002G037082P07AtanDown := by
  have hBridge1 : q11EdgeS002G037082P07AtanRatio = N3.frac (-16295320626558577859) (194517836124984311436) := rfl
  have hInt2 : 0 < (194517836124984311436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-92109262905 : Int) * 194517836124984311436 ≤ (-16295320626558577859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108636222294199069996 rfl
  have hInt4 : (-16295320626558577859 : Int) * 1099511627776 < ((-92109262905 : Int)+1) * 194517836124984311436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85881613830785241439 rfl
  have hBridge5 : (rdn q11EdgeS002G037082P07AtanRatio) = N3.frac (-92109262905) 1099511627776 := root129_rdn_cert (-92109262905 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92109262905 : Int) * 1099511627776 = (-92109262905 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082P07AtanRatio) = q11EdgeS002G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082P07AtanUp_exact : rup q11EdgeS002G037082P07AtanRatio = q11EdgeS002G037082P07AtanUp := by
  have hBridge1 : q11EdgeS002G037082P07AtanRatio = N3.frac (-16295320626558577859) (194517836124984311436) := rfl
  have hInt2 : 0 < (194517836124984311436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-92109262904 : Int)-1) * 194517836124984311436 < (-16295320626558577859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108636222294199069995 rfl
  have hInt4 : (-16295320626558577859 : Int) * 1099511627776 ≤ (-92109262904 : Int) * 194517836124984311436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85881613830785241440 rfl
  have hBridge5 : (rup q11EdgeS002G037082P07AtanRatio) = N3.frac (-92109262904) 1099511627776 := root129_rup_cert (-92109262904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082P07AtanUp = N3.frac (-11513657863) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-92109262904 : Int) * 137438953472 = (-11513657863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082P07AtanRatio) = q11EdgeS002G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082P07AtanH0 : Rat := ((18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907 : Rat) / (7 * 2 ^ 400))
def q11EdgeS002G037082P07AtanH1 : Rat := ((14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127 : Rat) / (21 * 2 ^ 320))
def q11EdgeS002G037082P07AtanH2 : Rat := ((12306268167216823688964019449072620948027437419783794083606998396417280807 : Rat) / (35 * 2 ^ 240))
def q11EdgeS002G037082P07AtanH3 : Rat := ((1453570035057012179882203069828271496597362562901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G037082P07AtanH4 : Rat := ((1201984269904072658219701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082P07AtanP1 : Rat := ((8484116312902409039025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G037082P07AtanP2 : Rat := ((71980229610856767840990836225314023972950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G037082P07AtanP3 : Rat := ((610688640247930926167279481436013282633186231085381186100023140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G037082P07AtanP4 : Rat := ((5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G037082P07AtanP5 : Rat := ((43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G037082P07AtanP6 : Rat := ((372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G037082P07AtanH6_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 6 0 = q11EdgeS002G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082P07AtanH5_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 5 1 = q11EdgeS002G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8484116312902409039025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH6)) = q11EdgeS002G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 5 0 q11EdgeS002G037082P07AtanH6 q11EdgeS002G037082P07AtanH5 q11EdgeS002G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46f0abb6a0c5cba1 : q11EdgeS002G037082P07AtanH4 = N3.frac (1201984269904072658219701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanH4_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 4 2 = q11EdgeS002G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH4 = N3.frac (1201984269904072658219701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46f0abb6a0c5cba1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8484116312902409039025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-771283301172946276275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH5) = N3.frac (-771283301172946276275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-771283301172946276275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1201984269904072658219701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH5)) = N3.frac (1201984269904072658219701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1201984269904072658219701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1201984269904072658219701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH5)) = q11EdgeS002G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 4 1 q11EdgeS002G037082P07AtanH5 q11EdgeS002G037082P07AtanH4 q11EdgeS002G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7404fb4a6813eaa8 : q11EdgeS002G037082P07AtanH3 = N3.frac (1453570035057012179882203069828271496597362562901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanH3_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 3 3 = q11EdgeS002G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH3 = N3.frac (1453570035057012179882203069828271496597362562901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7404fb4a6813eaa8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH4 = N3.frac (1201984269904072658219701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46f0abb6a0c5cba1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8484116312902409039025 : Int) * (1201984269904072658219701 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1133086039127248331640251841144503294081425725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH4) = N3.frac (-1133086039127248331640251841144503294081425725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1133086039127248331640251841144503294081425725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1453570035057012179882203069828271496597362562901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH4)) = N3.frac (1453570035057012179882203069828271496597362562901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1453570035057012179882203069828271496597362562901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1453570035057012179882203069828271496597362562901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH4)) = q11EdgeS002G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 3 2 q11EdgeS002G037082P07AtanH4 q11EdgeS002G037082P07AtanH3 q11EdgeS002G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c8d823e5fdb3e7a : q11EdgeS002G037082P07AtanH2 = N3.frac (12306268167216823688964019449072620948027437419783794083606998396417280807) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanH2_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 2 4 = q11EdgeS002G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH2 = N3.frac (12306268167216823688964019449072620948027437419783794083606998396417280807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c8d823e5fdb3e7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH3 = N3.frac (1453570035057012179882203069828271496597362562901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7404fb4a6813eaa8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8484116312902409039025 : Int) * (1453570035057012179882203069828271496597362562901 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-12332257246373323623812611225561732552989971669107724648849002526211525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH3) = N3.frac (-12332257246373323623812611225561732552989971669107724648849002526211525) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-12332257246373323623812611225561732552989971669107724648849002526211525 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12306268167216823688964019449072620948027437419783794083606998396417280807 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH3)) = N3.frac (12306268167216823688964019449072620948027437419783794083606998396417280807) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12306268167216823688964019449072620948027437419783794083606998396417280807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12306268167216823688964019449072620948027437419783794083606998396417280807 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH3)) = q11EdgeS002G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 2 3 q11EdgeS002G037082P07AtanH3 q11EdgeS002G037082P07AtanH2 q11EdgeS002G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33ad35cc43e06d0c : q11EdgeS002G037082P07AtanH1 = N3.frac (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127) (((21 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanH1_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 1 5 = q11EdgeS002G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH1 = N3.frac (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ad35cc43e06d0c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH2 = N3.frac (12306268167216823688964019449072620948027437419783794083606998396417280807) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c8d823e5fdb3e7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8484116312902409039025 : Int) * (12306268167216823688964019449072620948027437419783794083606998396417280807 : Int) * (((7 * 2 ^ 320 : Nat) : Int) : Int) = (-20881562101687177026225946732586630589318303966778880633859929206931593276405771631989689298635 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH2) = N3.frac (-20881562101687177026225946732586630589318303966778880633859929206931593276405771631989689298635) (((7 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 320 : Nat) : Int) + (-20881562101687177026225946732586630589318303966778880633859929206931593276405771631989689298635 : Int) * 3) * (((21 * 2 ^ 320 : Nat) : Int) : Int) = (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127 : Int) * 3 * ((7 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH2)) = N3.frac (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127) (((21 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127 : Int) * ((21 * 2 ^ 320 : Nat) : Int) = (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127 : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH2)) = q11EdgeS002G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 1 4 q11EdgeS002G037082P07AtanH2 q11EdgeS002G037082P07AtanH1 q11EdgeS002G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e8882de2a764b90 : q11EdgeS002G037082P07AtanH0 = N3.frac (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907) (((7 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanH0_exact : hsum (-q11EdgeS002G037082P07AtanDown ^ 2) 0 6 = q11EdgeS002G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge8 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (-8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082P07AtanH0 = N3.frac (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e8882de2a764b90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082P07AtanH1 = N3.frac (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127) (((21 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33ad35cc43e06d0c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8484116312902409039025 : Int) * (14889264565141309045686474102989104910450976744596232747727711467134743300635266535264765540660127 : Int) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (-42107417461411724529186640461394634615251792705815510237402989016086508965423973782141282702827700358060221256734818725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((21 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH1) = N3.frac (-42107417461411724529186640461394634615251792705815510237402989016086508965423973782141282702827700358060221256734818725) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 400 : Nat) : Int) + (-42107417461411724529186640461394634615251792705815510237402989016086508965423973782141282702827700358060221256734818725 : Int) * 1) * (((7 * 2 ^ 400 : Nat) : Int) : Int) = (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907 : Int) * 1 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH1)) = N3.frac (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907) (((7 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) = (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907 : Int) * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082P07AtanDown ^ 2)) * q11EdgeS002G037082P07AtanH1)) = q11EdgeS002G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082P07AtanDown ^ 2) 0 5 q11EdgeS002G037082P07AtanH1 q11EdgeS002G037082P07AtanH0 q11EdgeS002G037082P07AtanH1_exact hBridge33
theorem q11EdgeS002G037082P07AtanP0_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e59ab5544127f854 : q11EdgeS002G037082P07AtanP1 = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP1_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP1 = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e59ab5544127f854
  have hBridge2 : q11EdgeS002G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP0 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8484116312902409039025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8484116312902409039025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP0 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 0 q11EdgeS002G037082P07AtanP0 q11EdgeS002G037082P07AtanP1 q11EdgeS002G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f3b531acab47e88 : q11EdgeS002G037082P07AtanP2 = N3.frac (71980229610856767840990836225314023972950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP2_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP2 = N3.frac (71980229610856767840990836225314023972950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f3b531acab47e88
  have hBridge2 : q11EdgeS002G037082P07AtanP1 = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e59ab5544127f854
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8484116312902409039025 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (71980229610856767840990836225314023972950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP1 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (71980229610856767840990836225314023972950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71980229610856767840990836225314023972950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (71980229610856767840990836225314023972950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP1 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 1 q11EdgeS002G037082P07AtanP1 q11EdgeS002G037082P07AtanP2 q11EdgeS002G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97df69e310143508 : q11EdgeS002G037082P07AtanP3 = N3.frac (610688640247930926167279481436013282633186231085381186100023140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP3_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP3 = N3.frac (610688640247930926167279481436013282633186231085381186100023140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97df69e310143508
  have hBridge2 : q11EdgeS002G037082P07AtanP2 = N3.frac (71980229610856767840990836225314023972950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f3b531acab47e88
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71980229610856767840990836225314023972950625 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (610688640247930926167279481436013282633186231085381186100023140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP2 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (610688640247930926167279481436013282633186231085381186100023140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610688640247930926167279481436013282633186231085381186100023140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (610688640247930926167279481436013282633186231085381186100023140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP2 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 2 q11EdgeS002G037082P07AtanP2 q11EdgeS002G037082P07AtanP3 q11EdgeS002G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_26f3c8850987899f : q11EdgeS002G037082P07AtanP4 = N3.frac (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP4_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP4 = N3.frac (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f3c8850987899f
  have hBridge2 : q11EdgeS002G037082P07AtanP3 = N3.frac (610688640247930926167279481436013282633186231085381186100023140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97df69e310143508
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610688640247930926167279481436013282633186231085381186100023140625 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP3 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP3 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 3 q11EdgeS002G037082P07AtanP3 q11EdgeS002G037082P07AtanP4 q11EdgeS002G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ece94fda4bdd4b29 : q11EdgeS002G037082P07AtanP5 = N3.frac (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP5_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP5 = N3.frac (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ece94fda4bdd4b29
  have hBridge2 : q11EdgeS002G037082P07AtanP4 = N3.frac (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_26f3c8850987899f
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5181153454831661443934702773941374378678154689093433294096734409828368944861668687890625 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP4 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP4 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 4 q11EdgeS002G037082P07AtanP4 q11EdgeS002G037082P07AtanP5 q11EdgeS002G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eac7e6b9f28b879a : q11EdgeS002G037082P07AtanP6 = N3.frac (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanP6_exact : (q11EdgeS002G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G037082P07AtanP6 = N3.frac (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eac7e6b9f28b879a
  have hBridge2 : q11EdgeS002G037082P07AtanP5 = N3.frac (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ece94fda4bdd4b29
  have hBridge3 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-92109262905 : Int) * (-92109262905 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8484116312902409039025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082P07AtanDown ^ 2) = (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanDown) := pow_two q11EdgeS002G037082P07AtanDown
  have hBridge10 : (q11EdgeS002G037082P07AtanDown ^ 2) = N3.frac (8484116312902409039025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43957508545787973780763583614032921942923634660547595925275100499720332389618980833188260086572311560556640625 : Int) * (8484116312902409039025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082P07AtanP5 * (q11EdgeS002G037082P07AtanDown ^ 2)) = N3.frac (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082P07AtanP5 * (q11EdgeS002G037082P07AtanDown ^ 2)) = q11EdgeS002G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082P07AtanDown ^ 2) 5 q11EdgeS002G037082P07AtanP5 q11EdgeS002G037082P07AtanP6 q11EdgeS002G037082P07AtanP5_exact hBridge19
def q11EdgeS002G037082P07AtanSeries : QI := ⟨((-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855 : Rat) / (91 * 2 ^ 520)), ((-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089 : Rat) / (91 * 2 ^ 520))⟩
def q11EdgeS002G037082P07AtanShifted : QI := ⟨((24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701 : Rat) / (43392181396484375 * 2 ^ 520)), ((24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS002G037082P07AtanPositive : QI := ⟨((209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Rat) / (43392181396484375 * 2 ^ 520)), ((209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS002G037082P07AtanValue : QI := ⟨((774823316047 : Rat) / 549755813888), ((48426457253 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_86091480c3b14917 : q11EdgeS002G037082P07AtanSeries.lo = N3.frac (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd99a5db92ee873e : q11EdgeS002G037082P07AtanSeries.hi = N3.frac (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089) (((91 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanSeries_exact : atser q11EdgeS002G037082P07AtanRatio = q11EdgeS002G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082P07AtanRatio q11EdgeS002G037082P07AtanDown q11EdgeS002G037082P07AtanUp q11EdgeS002G037082P07AtanH0 q11EdgeS002G037082P07AtanP6 q11EdgeS002G037082P07AtanSeries
    q11EdgeS002G037082P07AtanDown_exact q11EdgeS002G037082P07AtanUp_exact q11EdgeS002G037082P07AtanH0_exact q11EdgeS002G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07AtanDown = N3.frac (-92109262905) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G037082P07AtanUp = N3.frac (-11513657863) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G037082P07AtanH0 = N3.frac (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907) (((7 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9e8882de2a764b90
  have hBridge7 : q11EdgeS002G037082P07AtanP6 = N3.frac (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eac7e6b9f28b879a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-92109262905 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92109262904 rfl
  have hBridge11 : q11EdgeS002G037082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (-92109262905 : Int) * (18033641729146948403062247563559688485692688757098749079577212506768446845152464388625376190258137119693261982552497634907 : Int) * (((7 * 2 ^ 440 : Nat) : Int) : Int) = (-1661065447164575071836130467912115044388569199763946364017404233032988962418666167180544867063014051773366120907969527618039568224835 : Int) * 1099511627776 * ((7 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) = N3.frac (-1661065447164575071836130467912115044388569199763946364017404233032988962418666167180544867063014051773366120907969527618039568224835) (((7 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G037082P07AtanDown) = N3.frac (92109262905) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-92109262905) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (92109262905 : Int) * (372940615327866800291542382186293386680835827389106994494996151356318132615541257184637514746963992290100253508019191160488525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) = N3.frac (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat)) = N3.frac (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt33 : ((-1661065447164575071836130467912115044388569199763946364017404233032988962418666167180544867063014051773366120907969527618039568224835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) - (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat))) = N3.frac (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((7 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt38 : ((-1661065447164575071836130467912115044388569199763946364017404233032988962418666167180544867063014051773366120907969527618039568224835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (34351285185186955880874807928747286241247932550126455889113988212242279209903544946893996972953920916417237279177288204386889633440845947265625 : Int) * ((7 * 2 ^ 440 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26105363792910427149596119499405216061234344199052486193191380864378651610495626766702311237362123372194306444179673628312561062940142436348878916149773193105 : Int) * ((7 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) + (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat))) = N3.frac (-26105363792910427149596119499405216061234344199052486193191380864378651610495626766702311237362123372194306444179673628312561062940142436348878916149773193105) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11513657863 : Int) * 1099511627776 - (-92109262905 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G037082P07AtanUp - q11EdgeS002G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt48 : ((-26105363792910427149596119499405216061234344199052486193191380864378651610495626766702311237362123372194306444179673628312561062940142436348878916149773193105 : Int) * 1099511627776 + (1 : Int) * ((91 * 2 ^ 520 : Nat) : Int)) * (((91 * 2 ^ 520 : Nat) : Int) : Int) = (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089 : Int) * ((91 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) + (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P07AtanUp - q11EdgeS002G037082P07AtanDown)) = N3.frac (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089) (((91 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G037082P07AtanSeries.lo = N3.frac (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86091480c3b14917
  have hBridge53 : q11EdgeS002G037082P07AtanSeries.hi = N3.frac (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd99a5db92ee873e
  have hInt54 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt55 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt56 : (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) - (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat))) = q11EdgeS002G037082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt59 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt60 : (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089 : Int) * ((91 * 2 ^ 520 : Nat) : Int) = (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089 : Int) * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G037082P07AtanDown * q11EdgeS002G037082P07AtanH0) + (((-q11EdgeS002G037082P07AtanDown) * q11EdgeS002G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G037082P07AtanUp - q11EdgeS002G037082P07AtanDown)) = q11EdgeS002G037082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8719b0b52f4fd7f3 : q11EdgeS002G037082P07AtanShifted.lo = N3.frac (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17343c7c3cca9eed : q11EdgeS002G037082P07AtanShifted.hi = N3.frac (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanShifted_exact : atanS q11EdgeS002G037082P07AtanReduced = q11EdgeS002G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082P07AtanReduced q11EdgeS002G037082P07AtanRatio q11EdgeS002G037082P07AtanIndex q11EdgeS002G037082P07AtanSeries q11EdgeS002G037082P07AtanShifted
    q11EdgeS002G037082P07AtanIndex_exact q11EdgeS002G037082P07AtanRatio_exact q11EdgeS002G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G037082P07AtanSeries.lo = N3.frac (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86091480c3b14917
  have hBridge9 : q11EdgeS002G037082P07AtanSeries.hi = N3.frac (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089) (((91 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd99a5db92ee873e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-26105363792910908067588712116787548308545346661059863664247082634761099206330598158611249886991379888151927799072503469634469544975003852803747087993034911855 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G037082P07AtanSeries.lo) = N3.frac (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((91 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 91 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 90)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((91 * 2 ^ 520 : Nat) : Int) + (-26105363792626348031517364206349490713323166065229363762208868489650468327169717938469712565931175516815528674804129377580513060256656670562063682186900787089 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667 : Int) * 1000000000000000000000 * ((91 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G037082P07AtanSeries.hi) = N3.frac (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G037082P07AtanShifted.lo = N3.frac (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8719b0b52f4fd7f3
  have hBridge21 : q11EdgeS002G037082P07AtanShifted.hi = N3.frac (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17343c7c3cca9eed
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G037082P07AtanSeries.lo) = q11EdgeS002G037082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G037082P07AtanSeries.hi) = q11EdgeS002G037082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G037082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d821fda9edf03b3a : q11EdgeS002G037082P07AtanPositive.lo = N3.frac (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc7a44eeb3443d7a : q11EdgeS002G037082P07AtanPositive.hi = N3.frac (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082P07AtanPositive_exact : atanP q11EdgeS002G037082P07AtanMagnitude = q11EdgeS002G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082P07AtanMagnitude q11EdgeS002G037082P07AtanReduced q11EdgeS002G037082P07AtanShifted q11EdgeS002G037082P07AtanPositive
    q11EdgeS002G037082P07AtanReduced_exact q11EdgeS002G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07AtanMagnitude = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129336553618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129336553618749999999 rfl
  have hInt7 : (1 : Int) * 129336553618750000000 < (794366665126495823603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665030111507745823602 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082P07AtanShifted.lo = N3.frac (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8719b0b52f4fd7f3
  have hBridge24 : q11EdgeS002G037082P07AtanShifted.hi = N3.frac (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17343c7c3cca9eed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (24038936418421864234488626816636958574039263167960788601694017635091685206373768175967771984678441860432000761276620802701951785426783470830235269683712019170088853555268667 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P07AtanShifted.hi) = N3.frac (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) - (24038936418286175435252307991148895200814273482641409422307052475950301238299076215190765000564085308270043949577437120948368616893948492572549843584836811577628108423541701 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P07AtanShifted.lo) = N3.frac (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082P07AtanPositive.lo = N3.frac (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d821fda9edf03b3a
  have hBridge46 : q11EdgeS002G037082P07AtanPositive.hi = N3.frac (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc7a44eeb3443d7a
  have hInt47 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082P07AtanShifted.hi) = q11EdgeS002G037082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082P07AtanShifted.lo) = q11EdgeS002G037082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082P07AtanValue_exact : atanI q11EdgeS002G037082P07AtanArgument = q11EdgeS002G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082P07AtanArgument q11EdgeS002G037082P07AtanMagnitude q11EdgeS002G037082P07AtanPositive q11EdgeS002G037082P07AtanValue
    q11EdgeS002G037082P07AtanMagnitude_exact q11EdgeS002G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07AtanArgument = N3.frac (794366665126495823603) (129336553618750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (129336553618750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129336553618749999999 rfl
  have hInt7 : (0 : Int) * 129336553618750000000 ≤ (794366665126495823603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794366665126495823603 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082P07AtanPositive.lo = N3.frac (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d821fda9edf03b3a
  have hBridge10 : q11EdgeS002G037082P07AtanPositive.hi = N3.frac (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc7a44eeb3443d7a
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1549646632094 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 89062650799290876325120621963150682457601089502736733540721794955929215641433282225693612442906389705110685883970397727908373867065179322499897108933667330029870678433333248 rfl
  have hInt13 : (209914325990270023947056510838569086445449957174785944306263379604025659785390894981694914355724460679837462127590582171138747360631116482776873538181085396420667911415903173 : Int) * 1099511627776 < ((1549646632094 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 59876621859983578760479509242505078968256123592222714380767962292444872094979410021495176757922249445254658243833585503011011305772606061426550896382940669970129321566666751 rfl
  have hBridge14 : (rdn q11EdgeS002G037082P07AtanPositive.lo) = N3.frac (1549646632094) 1099511627776 := root129_rdn_cert (1549646632094 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1549646632096 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 89314791478114509356875269581466753016913186687587329074322838195127216664083124517612362038587341438434048132750999986422920254748569592799844669693036998114314428721659903 rfl
  have hInt17 : (209914325990405712747037526027353522094102947516133602292779630828641840993073035728713791778520880693235362885293909048644157249802971377189155890144149530932760896574213179 : Int) * 1099511627776 ≤ (1549646632096 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59624481181159945728724861624189008408944026407372118847166919053246871072329567729576427162241297711931295995052983244496464918089215791126603335623571001885685571278340096 rfl
  have hBridge18 : (rup q11EdgeS002G037082P07AtanPositive.hi) = N3.frac (1549646632096) 1099511627776 := root129_rup_cert (1549646632096 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082P07AtanValue.lo = N3.frac (774823316047) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082P07AtanValue.hi = N3.frac (48426457253) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1549646632094 : Int) * 549755813888 = (774823316047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082P07AtanPositive.lo) = q11EdgeS002G037082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1549646632096 : Int) * 34359738368 = (48426457253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082P07AtanPositive.hi) = q11EdgeS002G037082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082P07 : EV := ⟨⟨((-91101539761 : Rat) / 137438953472), ((-728812318085 : Rat) / 1099511627776)⟩, ⟨((134548720525 : Rat) / 549755813888), ((269097441051 : Rat) / 1099511627776)⟩, ⟨((774823316047 : Rat) / 549755813888), ((48426457253 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G037082P07AtU_exact : edge q11EdgeS002G037082P07U q11EdgeS002G037082Y = q11EdgeS002G037082P07 := by
  refine q11Edge082_exact q11EdgeS002G037082P07U q11EdgeS002G037082Y q11EdgeS002G037082P07LogArgument q11EdgeS002G037082P07AtanArgument q11EdgeS002G037082P07LogValue q11EdgeS002G037082P07AtanValue q11EdgeS002G037082P07
    q11EdgeS002G037082P07LogArgument_exact q11EdgeS002G037082P07AtanArgument_exact q11EdgeS002G037082P07LogValue_exact q11EdgeS002G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082P07U = N3.frac (794366665126495823603) (630103775779096750625) := rfl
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
  have hInt17 : 0 < (630103775779096750625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630103775779096750624 rfl
  have hInt18 : (0 : Int) * 630103775779096750625 ≤ (794366665126495823603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794366665126495823603 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082P07LogValue.lo = N3.frac (134548720525) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G037082P07LogValue.hi = N3.frac (269097441051) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (134548720525 : Int) * (549755813888 : Int) = (134548720525 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) = N3.frac (134548720525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (269097441051 : Int) * (1099511627776 : Int) = (269097441051 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) = N3.frac (269097441051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082P07AtanValue.lo = N3.frac (774823316047) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082P07AtanValue.hi = N3.frac (48426457253) (34359738368) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((134548720525 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-415207093363 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-415207093363) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (794366665126495823603 : Int) * (-415207093363 : Int) * (346403214087339195437343047680000 : Int) = (-329826674091631907635760400046889 : Int) * 630103775779096750625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (-329826674091631907635760400046889) (346403214087339195437343047680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (774823316047 : Int) * (4330040176091739942966788096 : Int) = (1252662217012131159938515625 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.lo) = N3.frac (1252662217012131159938515625) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346403214087339195437343047680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329826674091631907635760400046889 : Int) * 4330040176091739942966788096 + (1252662217012131159938515625 : Int) * 346403214087339195437343047680000) * (346403214087339195437343047680000 : Int) = (-229613696730661414840679150046889 : Int) * 346403214087339195437343047680000 * 4330040176091739942966788096 := rfl
  have hBridge57 : ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.lo)) = N3.frac (-229613696730661414840679150046889) (346403214087339195437343047680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((269097441051 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-830414186725 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-830414186725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (630103775779096750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27712257126987135634987443814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (794366665126495823603 : Int) * (-830414186725 : Int) * (27712257126987135634987443814400 : Int) = (-26386133927298777944255772170807 : Int) * 630103775779096750625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (-26386133927298777944255772170807) (27712257126987135634987443814400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (270627511005733746435424256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (48426457253 : Int) * (270627511005733746435424256 : Int) = (78291388563359241678671875 : Int) * 1008166041246554801 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.hi) = N3.frac (78291388563359241678671875) (270627511005733746435424256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27712257126987135634987443814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (270627511005733746435424256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27712257126987135634987443814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26386133927298777944255772170807 : Int) * 270627511005733746435424256 + (78291388563359241678671875 : Int) * 27712257126987135634987443814400) * (27712257126987135634987443814400 : Int) = (-18369095738410791596359772170807 : Int) * 27712257126987135634987443814400 * 270627511005733746435424256 := rfl
  have hBridge77 : ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.hi)) = N3.frac (-18369095738410791596359772170807) (27712257126987135634987443814400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346403214087339195437343047680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-728812318088 : Int) * 346403214087339195437343047680000 ≤ (-229613696730661414840679150046889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133074638040523569932439321051136 rfl
  have hInt80 : (-229613696730661414840679150046889 : Int) * 1099511627776 < ((-728812318088 : Int)+1) * 346403214087339195437343047680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213328576046815625504903726628863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.lo))) = N3.frac (-728812318088) 1099511627776 := root129_rdn_cert (-728812318088 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27712257126987135634987443814400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-728812318085 : Int)-1) * 27712257126987135634987443814400 < (-18369095738410791596359772170807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1534635758259836228036269703167 rfl
  have hInt84 : (-18369095738410791596359772170807 : Int) * 1099511627776 ≤ (-728812318085 : Int) * 27712257126987135634987443814400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26177621368727299406951174111232 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.hi))) = N3.frac (-728812318085) 1099511627776 := root129_rup_cert (-728812318085 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082P07.g.lo = N3.frac (-91101539761) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-728812318088 : Int) * 137438953472 = (-91101539761 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.lo))) = q11EdgeS002G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082P07.g.hi = N3.frac (-728812318085) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-728812318085 : Int) * 1099511627776 = (-728812318085 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082P07AtanValue.hi))) = q11EdgeS002G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082P07.l.lo = N3.frac (134548720525) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (134548720525 : Int) * 549755813888 = (134548720525 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.lo) = q11EdgeS002G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082P07.l.hi = N3.frac (269097441051) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (269097441051 : Int) * 1099511627776 = (269097441051 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082P07LogValue.hi) = q11EdgeS002G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082P07.a.lo = N3.frac (774823316047) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (774823316047 : Int) * 549755813888 = (774823316047 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082P07AtanValue.lo = q11EdgeS002G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082P07.a.hi = N3.frac (48426457253) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (48426457253 : Int) * 34359738368 = (48426457253 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G037082P07AtanValue.hi = q11EdgeS002G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082P07_exact : edge (q11EdgeS002G037082X - pinnedEdge 7) q11EdgeS002G037082Y = q11EdgeS002G037082P07 := by
  rw [q11EdgeS002G037082P07U_exact]
  exact q11EdgeS002G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
