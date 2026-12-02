/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082F00U : Rat := ((908377440383007072861 : Rat) / 312864323564914445000)
def q11EdgeS001G004082F00LogArgument : Rat := ((825746620823898519161587979541551362725321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082F00AtanArgument : Rat := ((302792480127669024287 : Rat) / 8144845862500000000)
theorem q11EdgeS001G004082F00U_exact : q11EdgeS001G004082X + frequencyEdge 0 = q11EdgeS001G004082F00U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 2 + (1 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (908377440383007072861 : Int) * 312864323564914445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G004082X + frequencyEdge 0) = N3.frac (908377440383007072861) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082F00U = N3.frac (908377440383007072861) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (908377440383007072861 : Int) * 312864323564914445000 = (908377440383007072861 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X + frequencyEdge 0) = q11EdgeS001G004082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082F00LogArgument_exact : q11EdgeS001G004082F00U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082F00LogArgument := by
  have hBridge1 : q11EdgeS001G004082F00U = N3.frac (908377440383007072861) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (908377440383007072861 : Int) * (908377440383007072861 : Int) * (97884084959731480094819800169658025000000 : Int) = (825149574196783568841431729541551362725321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082F00U * q11EdgeS001G004082F00U) = N3.frac (825149574196783568841431729541551362725321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00U ^ 2) = (q11EdgeS001G004082F00U * q11EdgeS001G004082F00U) := pow_two q11EdgeS001G004082F00U
  have hBridge8 : (q11EdgeS001G004082F00U ^ 2) = N3.frac (825149574196783568841431729541551362725321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((825149574196783568841431729541551362725321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082F00U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082F00LogArgument = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 = (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082F00U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082F00AtanArgument_exact : q11EdgeS001G004082F00U / q11EdgeS001G004082Y = q11EdgeS001G004082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G004082F00U = N3.frac (908377440383007072861) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (908377440383007072861 : Int) * 62572864712982889 * (8144845862500000000 : Int) = (302792480127669024287 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082F00U / q11EdgeS001G004082Y) = N3.frac (302792480127669024287) (8144845862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082F00AtanArgument = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hInt10 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302792480127669024287 : Int) * 8144845862500000000 = (302792480127669024287 : Int) * 8144845862500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082F00U / q11EdgeS001G004082Y) = q11EdgeS001G004082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082F00LogK : Int := 3
def q11EdgeS001G004082F00LogDown : Rat := ((579715034603 : Rat) / 549755813888)
def q11EdgeS001G004082F00LogUp : Rat := ((1159430069207 : Rat) / 1099511627776)
def q11EdgeS001G004082F00LogY : Rat := ((29959220715 : Rat) / 1129470848491)
theorem q11EdgeS001G004082F00LogK_exact : logRed q11EdgeS001G004082F00LogArgument = q11EdgeS001G004082F00LogK := by
  have hBridge1 : q11EdgeS001G004082F00LogArgument = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10074506708187514274730632513336490169081 : Int) * 825746620823898519161587979541551362725321 + (-84988176312583250548523506748629129166570 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082F00LogArgument.num = (825746620823898519161587979541551362725321 : Int) ∧ q11EdgeS001G004082F00LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (10074506708187514274730632513336490169081) (-84988176312583250548523506748629129166570) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 825746620823898519161587979541551362725321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (825746620823898519161587979541551362725321 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 825746620823898519161587979541551362725321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (783072679677851840758558401357264200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (825746620823898519161587979541551362725321 : Int) * 1 * (783072679677851840758558401357264200000000 : Int) = (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082F00LogArgument / pow2z (3 : Int)) = N3.frac (825746620823898519161587979541551362725321) (783072679677851840758558401357264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (783072679677851840758558401357264200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783072679677851840758558401357264199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (825746620823898519161587979541551362725321 : Int) * 3 ≤ (4 : Int) * 783072679677851840758558401357264200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 655050856239711805549469666804402711824037 rfl
  have hBridge42 : (q11EdgeS001G004082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (783072679677851840758558401357264200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783072679677851840758558401357264199999999 rfl
  have hInt45 : (2 : Int) * 783072679677851840758558401357264200000000 ≤ (825746620823898519161587979541551362725321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 911094503115991875967647135910125688175963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G004082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 825746620823898519161587979541551362725321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G004082F00LogDown_exact : rdn (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK) = q11EdgeS001G004082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogArgument = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783072679677851840758558401357264200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825746620823898519161587979541551362725321 : Int) * 1 * (783072679677851840758558401357264200000000 : Int) = (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK) = N3.frac (825746620823898519161587979541551362725321) (783072679677851840758558401357264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783072679677851840758558401357264200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159430069206 : Int) * 783072679677851840758558401357264200000000 ≤ (825746620823898519161587979541551362725321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396489529483667336320569321602479082116096 rfl
  have hInt18 : (825746620823898519161587979541551362725321 : Int) * 1099511627776 < ((1159430069206 : Int)+1) * 783072679677851840758558401357264200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386583150194184504437989079754785117883903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK)) = N3.frac (1159430069206) 1099511627776 := root129_rdn_cert (1159430069206 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F00LogDown = N3.frac (579715034603) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159430069206 : Int) * 549755813888 = (579715034603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK)) = q11EdgeS001G004082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F00LogUp_exact : rup (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK) = q11EdgeS001G004082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G004082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G004082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogArgument = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (783072679677851840758558401357264200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825746620823898519161587979541551362725321 : Int) * 1 * (783072679677851840758558401357264200000000 : Int) = (825746620823898519161587979541551362725321 : Int) * 97884084959731480094819800169658025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK) = N3.frac (825746620823898519161587979541551362725321) (783072679677851840758558401357264200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (783072679677851840758558401357264200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159430069207 : Int)-1) * 783072679677851840758558401357264200000000 < (825746620823898519161587979541551362725321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396489529483667336320569321602479082116095 rfl
  have hInt18 : (825746620823898519161587979541551362725321 : Int) * 1099511627776 ≤ (1159430069207 : Int) * 783072679677851840758558401357264200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386583150194184504437989079754785117883904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK)) = N3.frac (1159430069207) 1099511627776 := root129_rup_cert (1159430069207 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082F00LogUp = N3.frac (1159430069207) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159430069207 : Int) * 1099511627776 = (1159430069207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082F00LogArgument / pow2z q11EdgeS001G004082F00LogK)) = q11EdgeS001G004082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082F00LogY_exact : logCoordinate q11EdgeS001G004082F00LogDown = q11EdgeS001G004082F00LogY := by
  have hBridge1 : q11EdgeS001G004082F00LogDown = N3.frac (579715034603) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579715034603 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (29959220715 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082F00LogDown - (1 : Rat)) = N3.frac (29959220715) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579715034603 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129470848491 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082F00LogDown + (1 : Rat)) = N3.frac (1129470848491) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29959220715 : Int) * 549755813888 * (1129470848491 : Int) = (29959220715 : Int) * 549755813888 * (1129470848491 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082F00LogDown - (1 : Rat)) / (q11EdgeS001G004082F00LogDown + (1 : Rat))) = N3.frac (29959220715) (1129470848491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082F00LogDown = ((q11EdgeS001G004082F00LogDown - (1 : Rat)) / (q11EdgeS001G004082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082F00LogDown = N3.frac (29959220715) (1129470848491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt23 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29959220715 : Int) * 1129470848491 = (29959220715 : Int) * 1129470848491 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082F00LogDown = q11EdgeS001G004082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082F00LogH0 : Rat := ((260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652 : Rat) / 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877)
def q11EdgeS001G004082F00LogH1 : Rat := ((204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037 : Rat) / 611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551)
def q11EdgeS001G004082F00LogH2 : Rat := ((159940777988550946191938032909950581678686677636363086062125626741821012832 : Rat) / 799301977406272271364670517568553854094633759985654609681907803841041639785)
def q11EdgeS001G004082F00LogH3 : Rat := ((17911440686820306276784536980579726426305792894471 : Rat) / 125311471672538215986621834138498202303502544603197)
def q11EdgeS001G004082F00LogH4 : Rat := ((14040826367653425012748916 : Rat) / 126294735361506968220731019)
def q11EdgeS001G004082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F00LogP1 : Rat := ((897554905850085111225 : Rat) / 1275704397590979476977081)
def q11EdgeS001G004082F00LogP2 : Rat := ((805604809015555148217583313576420621000625 : Rat) / 1627421710032963843982101742058418211733799280561)
def q11EdgeS001G004082F00LogP3 : Rat := ((723074548508332398256076991274335092344572552956324873919515625 : Rat) / 2076109032224083821726416928749490530115931844118583401771189100885822441)
def q11EdgeS001G004082F00LogP4 : Rat := ((648999108308989085417827754186709867907105546497978246064927457455996166776250390625 : Rat) / 2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721)
def q11EdgeS001G004082F00LogP5 : Rat := ((582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625 : Rat) / 3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401)
def q11EdgeS001G004082F00LogP6 : Rat := ((522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625 : Rat) / 4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481)
theorem q11EdgeS001G004082F00LogH6_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 6 0 = q11EdgeS001G004082F00LogH6 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082F00LogH5_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 5 1 = q11EdgeS001G004082F00LogH5 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1275704397590979476977081 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH6)) = q11EdgeS001G004082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 5 0 q11EdgeS001G004082F00LogH6 q11EdgeS001G004082F00LogH5 q11EdgeS001G004082F00LogH6_exact hBridge32
theorem q11EdgeS001G004082F00LogH4_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 4 2 = q11EdgeS001G004082F00LogH4 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH4 = N3.frac (14040826367653425012748916) (126294735361506968220731019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14032748373500774246747891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (1 : Int) * (14032748373500774246747891 : Int) = (897554905850085111225 : Int) * 1275704397590979476977081 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH5) = N3.frac (897554905850085111225) (14032748373500774246747891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14032748373500774246747891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126294735361506968220731019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14032748373500774246747891 + (897554905850085111225 : Int) * 9) * (126294735361506968220731019 : Int) = (14040826367653425012748916 : Int) * 9 * 14032748373500774246747891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH5)) = N3.frac (14040826367653425012748916) (126294735361506968220731019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126294735361506968220731019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126294735361506968220731019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14040826367653425012748916 : Int) * 126294735361506968220731019 = (14040826367653425012748916 : Int) * 126294735361506968220731019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH5)) = q11EdgeS001G004082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 4 1 q11EdgeS001G004082F00LogH5 q11EdgeS001G004082F00LogH4 q11EdgeS001G004082F00LogH5_exact hBridge32
theorem q11EdgeS001G004082F00LogH3_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 3 3 = q11EdgeS001G004082F00LogH3 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH3 = N3.frac (17911440686820306276784536980579726426305792894471) (125311471672538215986621834138498202303502544603197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH4 = N3.frac (14040826367653425012748916) (126294735361506968220731019) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126294735361506968220731019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17901638810362602283803119162642600329071792086171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (14040826367653425012748916 : Int) * (17901638810362602283803119162642600329071792086171 : Int) = (1400268065386284711631116848160871033428686900 : Int) * 1275704397590979476977081 * 126294735361506968220731019 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH4) = N3.frac (1400268065386284711631116848160871033428686900) (17901638810362602283803119162642600329071792086171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17901638810362602283803119162642600329071792086171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125311471672538215986621834138498202303502544603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17901638810362602283803119162642600329071792086171 + (1400268065386284711631116848160871033428686900 : Int) * 7) * (125311471672538215986621834138498202303502544603197 : Int) = (17911440686820306276784536980579726426305792894471 : Int) * 7 * 17901638810362602283803119162642600329071792086171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH4)) = N3.frac (17911440686820306276784536980579726426305792894471) (125311471672538215986621834138498202303502544603197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125311471672538215986621834138498202303502544603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125311471672538215986621834138498202303502544603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17911440686820306276784536980579726426305792894471 : Int) * 125311471672538215986621834138498202303502544603197 = (17911440686820306276784536980579726426305792894471 : Int) * 125311471672538215986621834138498202303502544603197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH4)) = q11EdgeS001G004082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 3 2 q11EdgeS001G004082F00LogH4 q11EdgeS001G004082F00LogH3 q11EdgeS001G004082F00LogH4_exact hBridge32
theorem q11EdgeS001G004082F00LogH2_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 2 4 = q11EdgeS001G004082F00LogH2 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH2 = N3.frac (159940777988550946191938032909950581678686677636363086062125626741821012832) (799301977406272271364670517568553854094633759985654609681907803841041639785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH3 = N3.frac (17911440686820306276784536980579726426305792894471) (125311471672538215986621834138498202303502544603197) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (125311471672538215986621834138498202303502544603197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159860395481254454272934103513710770818926751997130921936381560768208327957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (17911440686820306276784536980579726426305792894471 : Int) * (159860395481254454272934103513710770818926751997130921936381560768208327957 : Int) = (16076501459298383800785879247962171951985127846432825148813194722536975 : Int) * 1275704397590979476977081 * 125311471672538215986621834138498202303502544603197 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH3) = N3.frac (16076501459298383800785879247962171951985127846432825148813194722536975) (159860395481254454272934103513710770818926751997130921936381560768208327957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159860395481254454272934103513710770818926751997130921936381560768208327957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (799301977406272271364670517568553854094633759985654609681907803841041639785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159860395481254454272934103513710770818926751997130921936381560768208327957 + (16076501459298383800785879247962171951985127846432825148813194722536975 : Int) * 5) * (799301977406272271364670517568553854094633759985654609681907803841041639785 : Int) = (159940777988550946191938032909950581678686677636363086062125626741821012832 : Int) * 5 * 159860395481254454272934103513710770818926751997130921936381560768208327957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH3)) = N3.frac (159940777988550946191938032909950581678686677636363086062125626741821012832) (799301977406272271364670517568553854094633759985654609681907803841041639785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (799301977406272271364670517568553854094633759985654609681907803841041639785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (799301977406272271364670517568553854094633759985654609681907803841041639785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159940777988550946191938032909950581678686677636363086062125626741821012832 : Int) * 799301977406272271364670517568553854094633759985654609681907803841041639785 = (159940777988550946191938032909950581678686677636363086062125626741821012832 : Int) * 799301977406272271364670517568553854094633759985654609681907803841041639785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH3)) = q11EdgeS001G004082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 2 3 q11EdgeS001G004082F00LogH3 q11EdgeS001G004082F00LogH2 q11EdgeS001G004082F00LogH3_exact hBridge32
theorem q11EdgeS001G004082F00LogH1_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 1 5 = q11EdgeS001G004082F00LogH1 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH1 = N3.frac (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037) (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH2 = N3.frac (159940777988550946191938032909950581678686677636363086062125626741821012832) (799301977406272271364670517568553854094633759985654609681907803841041639785) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (799301977406272271364670517568553854094633759985654609681907803841041639785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (159940777988550946191938032909950581678686677636363086062125626741821012832 : Int) * (203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517 : Int) = (28711125985820641928555083152906040159574282421250261165286285025585385873634658202466574447840 : Int) * 1275704397590979476977081 * 799301977406272271364670517568553854094633759985654609681907803841041639785 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH2) = N3.frac (28711125985820641928555083152906040159574282421250261165286285025585385873634658202466574447840) (203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517 + (28711125985820641928555083152906040159574282421250261165286285025585385873634658202466574447840 : Int) * 3) * (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 : Int) = (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037 : Int) * 3 * 203934609516069451302678554229798121032479425293073904939079866859194420242142473820825771820553517 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH2)) = N3.frac (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037) (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037 : Int) * 611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 = (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037 : Int) * 611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH2)) = q11EdgeS001G004082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 1 4 q11EdgeS001G004082F00LogH2 q11EdgeS001G004082F00LogH1 q11EdgeS001G004082F00LogH2_exact hBridge32
theorem q11EdgeS001G004082F00LogH0_exact : hsum (q11EdgeS001G004082F00LogY ^ 2) 0 6 = q11EdgeS001G004082F00LogH0 := by
  have hBridge1 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt2 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge6 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge8 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082F00LogH0 = N3.frac (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652) (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082F00LogH1 = N3.frac (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037) (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551) := rfl
  have hInt19 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (897554905850085111225 : Int) * (204020742894026913228464219479256839152958148140337655722575725714271176399763377795433171543897037 : Int) * (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) = (61039939559904249028497814243521983862830164271587017799882708274253422138343055379754525265281237101088234222697646775 : Int) * 1275704397590979476977081 * 611803828548208353908035662689394363097438275879221714817239600577583260726427421462477315461660551 := rfl
  have hBridge23 : ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH1) = N3.frac (61039939559904249028497814243521983862830164271587017799882708274253422138343055379754525265281237101088234222697646775) (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 + (61039939559904249028497814243521983862830164271587017799882708274253422138343055379754525265281237101088234222697646775 : Int) * 1) * (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) = (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652 : Int) * 1 * 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH1)) = N3.frac (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652) (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652 : Int) * 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 = (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652 : Int) * 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082F00LogY ^ 2) * q11EdgeS001G004082F00LogH1)) = q11EdgeS001G004082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 0 5 q11EdgeS001G004082F00LogH1 q11EdgeS001G004082F00LogH0 q11EdgeS001G004082F00LogH1_exact hBridge32
theorem q11EdgeS001G004082F00LogP0_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F00LogP0 := by
  have hBridge1 : q11EdgeS001G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082F00LogP1_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F00LogP1 := by
  have hBridge1 : q11EdgeS001G004082F00LogP1 = N3.frac (897554905850085111225) (1275704397590979476977081) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (897554905850085111225 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP0 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897554905850085111225 : Int) * 1275704397590979476977081 = (897554905850085111225 : Int) * 1275704397590979476977081 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP0 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 0 q11EdgeS001G004082F00LogP0 q11EdgeS001G004082F00LogP1 q11EdgeS001G004082F00LogP0_exact hBridge19
theorem q11EdgeS001G004082F00LogP2_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F00LogP2 := by
  have hBridge1 : q11EdgeS001G004082F00LogP2 = N3.frac (805604809015555148217583313576420621000625) (1627421710032963843982101742058418211733799280561) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP1 = N3.frac (897554905850085111225) (1275704397590979476977081) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1627421710032963843982101742058418211733799280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897554905850085111225 : Int) * (897554905850085111225 : Int) * (1627421710032963843982101742058418211733799280561 : Int) = (805604809015555148217583313576420621000625 : Int) * 1275704397590979476977081 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP1 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (805604809015555148217583313576420621000625) (1627421710032963843982101742058418211733799280561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1627421710032963843982101742058418211733799280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1627421710032963843982101742058418211733799280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805604809015555148217583313576420621000625 : Int) * 1627421710032963843982101742058418211733799280561 = (805604809015555148217583313576420621000625 : Int) * 1627421710032963843982101742058418211733799280561 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP1 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 1 q11EdgeS001G004082F00LogP1 q11EdgeS001G004082F00LogP2 q11EdgeS001G004082F00LogP1_exact hBridge19
theorem q11EdgeS001G004082F00LogP3_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F00LogP3 := by
  have hBridge1 : q11EdgeS001G004082F00LogP3 = N3.frac (723074548508332398256076991274335092344572552956324873919515625) (2076109032224083821726416928749490530115931844118583401771189100885822441) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP2 = N3.frac (805604809015555148217583313576420621000625) (1627421710032963843982101742058418211733799280561) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (1627421710032963843982101742058418211733799280561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2076109032224083821726416928749490530115931844118583401771189100885822441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (805604809015555148217583313576420621000625 : Int) * (897554905850085111225 : Int) * (2076109032224083821726416928749490530115931844118583401771189100885822441 : Int) = (723074548508332398256076991274335092344572552956324873919515625 : Int) * 1627421710032963843982101742058418211733799280561 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP2 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (723074548508332398256076991274335092344572552956324873919515625) (2076109032224083821726416928749490530115931844118583401771189100885822441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2076109032224083821726416928749490530115931844118583401771189100885822441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2076109032224083821726416928749490530115931844118583401771189100885822441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (723074548508332398256076991274335092344572552956324873919515625 : Int) * 2076109032224083821726416928749490530115931844118583401771189100885822441 = (723074548508332398256076991274335092344572552956324873919515625 : Int) * 2076109032224083821726416928749490530115931844118583401771189100885822441 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP2 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 2 q11EdgeS001G004082F00LogP2 q11EdgeS001G004082F00LogP3 q11EdgeS001G004082F00LogP2_exact hBridge19
theorem q11EdgeS001G004082F00LogP4_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F00LogP4 := by
  have hBridge1 : q11EdgeS001G004082F00LogP4 = N3.frac (648999108308989085417827754186709867907105546497978246064927457455996166776250390625) (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP3 = N3.frac (723074548508332398256076991274335092344572552956324873919515625) (2076109032224083821726416928749490530115931844118583401771189100885822441) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (2076109032224083821726416928749490530115931844118583401771189100885822441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (723074548508332398256076991274335092344572552956324873919515625 : Int) * (897554905850085111225 : Int) * (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 : Int) = (648999108308989085417827754186709867907105546497978246064927457455996166776250390625 : Int) * 2076109032224083821726416928749490530115931844118583401771189100885822441 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP3 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (648999108308989085417827754186709867907105546497978246064927457455996166776250390625) (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (648999108308989085417827754186709867907105546497978246064927457455996166776250390625 : Int) * 2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 = (648999108308989085417827754186709867907105546497978246064927457455996166776250390625 : Int) * 2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP3 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 3 q11EdgeS001G004082F00LogP3 q11EdgeS001G004082F00LogP4 q11EdgeS001G004082F00LogP3_exact hBridge19
theorem q11EdgeS001G004082F00LogP5_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F00LogP5 := by
  have hBridge1 : q11EdgeS001G004082F00LogP5 = N3.frac (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625) (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP4 = N3.frac (648999108308989085417827754186709867907105546497978246064927457455996166776250390625) (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648999108308989085417827754186709867907105546497978246064927457455996166776250390625 : Int) * (897554905850085111225 : Int) * (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 : Int) = (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625 : Int) * 2648501422286616250684137067919456117304927601208752012195842426742784678469382776893841192474721 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP4 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625) (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625 : Int) * 3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 = (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625 : Int) * 3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP4 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 4 q11EdgeS001G004082F00LogP4 q11EdgeS001G004082F00LogP5 q11EdgeS001G004082F00LogP4_exact hBridge19
theorem q11EdgeS001G004082F00LogP6_exact : (q11EdgeS001G004082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F00LogP6 := by
  have hBridge1 : q11EdgeS001G004082F00LogP6 = N3.frac (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625) (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481) := rfl
  have hBridge2 : q11EdgeS001G004082F00LogP5 = N3.frac (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625) (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401) := rfl
  have hBridge3 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hInt4 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge8 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge10 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge9.trans hBridge8
  have hInt11 : (3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (582512333555063888380008083560140859767625885088582823801420834452542457394258532590797228627902822265625 : Int) * (897554905850085111225 : Int) * (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 : Int) = (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625 : Int) * 3378704911437000130565407527527163069440367847498338205373535005213013993910968028586474323415415059634374006010588869401 * 1275704397590979476977081 := rfl
  have hBridge15 : (q11EdgeS001G004082F00LogP5 * (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625) (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625 : Int) * 4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 = (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625 : Int) * 4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 := rfl
  have hBridge19 : (q11EdgeS001G004082F00LogP5 * (q11EdgeS001G004082F00LogY ^ 2)) = q11EdgeS001G004082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00LogY ^ 2) 5 q11EdgeS001G004082F00LogP5 q11EdgeS001G004082F00LogP6 q11EdgeS001G004082F00LogP5_exact hBridge19
def q11EdgeS001G004082F00LogPositive : QI := ⟨((1172356472107 : Rat) / 549755813888), ((293089118027 : Rat) / 137438953472)⟩
theorem q11EdgeS001G004082F00LogPositive_exact : logPos q11EdgeS001G004082F00LogArgument q11EdgeS001G004082F00LogK = q11EdgeS001G004082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082F00LogArgument q11EdgeS001G004082F00LogK q11EdgeS001G004082F00LogDown q11EdgeS001G004082F00LogUp q11EdgeS001G004082F00LogY q11EdgeS001G004082F00LogH0 q11EdgeS001G004082F00LogP6 q11EdgeS001G004082F00LogPositive
    q11EdgeS001G004082F00LogDown_exact q11EdgeS001G004082F00LogUp_exact q11EdgeS001G004082F00LogY_exact q11EdgeS001G004082F00LogH0_exact q11EdgeS001G004082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00LogDown = N3.frac (579715034603) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082F00LogUp = N3.frac (1159430069207) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082F00LogY = N3.frac (29959220715) (1129470848491) := rfl
  have hBridge7 : q11EdgeS001G004082F00LogH0 = N3.frac (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652) (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877) := rfl
  have hBridge8 : q11EdgeS001G004082F00LogP6 = N3.frac (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625) (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579715034603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579715034602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129470848491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129470848490 rfl
  have hInt15 : (0 : Int) * 1129470848491 ≤ (29959220715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29959220715 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G004082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29959220715 : Int) * (260221318120208914302564877433835078330771154421643628831562078109676330953282881256538277428252240828947886697038040590652 : Int) * (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) = (7796027904311567765501061453647187920620886791473369649238305856311863176240788193395766790318911459687784298789374994806472233756180 : Int) * 1129470848491 * 260160278180649010053536379619591556346908324257372041813762195401402077531144538201158522902986959591846798462815342943877 := rfl
  have hBridge21 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0) = N3.frac (7796027904311567765501061453647187920620886791473369649238305856311863176240788193395766790318911459687784298789374994806472233756180) (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (7796027904311567765501061453647187920620886791473369649238305856311863176240788193395766790318911459687784298789374994806472233756180 : Int) * (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) = (15592055808623135531002122907294375841241773582946739298476611712623726352481576386791533580637822919375568597578749989612944467512360 : Int) * 1 * 293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) = N3.frac (15592055808623135531002122907294375841241773582946739298476611712623726352481576386791533580637822919375568597578749989612944467512360) (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4868277682433156583110385031474913984514455921985622205084175528910345409793463035546227791520541235706086208056164378741471852368664621123066536812168342171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29959220715 : Int) * (522836802700528742463939544554554447954971210118453251181433014680927879723592131643005498769233747497427456444790234619140625 : Int) * (4868277682433156583110385031474913984514455921985622205084175528910345409793463035546227791520541235706086208056164378741471852368664621123066536812168342171 : Int) = (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 1129470848491 * 4310228713682421916472797596708552113538530951299243721601787513867615767347776375524894991479955217834385572472500912796886904853867596979198481 := rfl
  have hBridge31 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) = N3.frac (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875) (4868277682433156583110385031474913984514455921985622205084175528910345409793463035546227791520541235706086208056164378741471852368664621123066536812168342171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129470848491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29959220715 : Int) * (29959220715 : Int) * (1275704397590979476977081 : Int) = (897554905850085111225 : Int) * 1129470848491 * 1129470848491 := rfl
  have hBridge36 : (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) = N3.frac (897554905850085111225) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G004082F00LogY ^ 2) = (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogY) := pow_two q11EdgeS001G004082F00LogY
  have hBridge38 : (q11EdgeS001G004082F00LogY ^ 2) = N3.frac (897554905850085111225) (1275704397590979476977081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1275704397590979476977081 - (897554905850085111225 : Int) * 1) * (1275704397590979476977081 : Int) = (1274806842685129391865856 : Int) * 1 * 1275704397590979476977081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2)) = N3.frac (1274806842685129391865856) (1275704397590979476977081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4868277682433156583110385031474913984514455921985622205084175528910345409793463035546227791520541235706086208056164378741471852368664621123066536812168342171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1275704397590979476977081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4864852479443216478883077892583107612355869143790782992072892560490928590075253145613268819129627061976480200459846019221394774803814653684248359545073565696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1274806842685129391865856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 1275704397590979476977081 * (4864852479443216478883077892583107612355869143790782992072892560490928590075253145613268819129627061976480200459846019221394774803814653684248359545073565696 : Int) = (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 4868277682433156583110385031474913984514455921985622205084175528910345409793463035546227791520541235706086208056164378741471852368664621123066536812168342171 * (1274806842685129391865856 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))) = N3.frac (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875) (4864852479443216478883077892583107612355869143790782992072892560490928590075253145613268819129627061976480200459846019221394774803814653684248359545073565696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4864852479443216478883077892583107612355869143790782992072892560490928590075253145613268819129627061976480200459846019221394774803814653684248359545073565696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * (2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 : Int) = (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 1 * 4864852479443216478883077892583107612355869143790782992072892560490928590075253145613268819129627061976480200459846019221394774803814653684248359545073565696 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2)))) = N3.frac (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875) (2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G004082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G004082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G004082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G004082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159430069207 : Int) * 549755813888 - (579715034603 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159430069206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579715034603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1159430069206 : Int) = (1 : Int) * 1099511627776 * (579715034603 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) / q11EdgeS001G004082F00LogDown) = N3.frac (1) (1159430069206) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((15592055808623135531002122907294375841241773582946739298476611712623726352481576386791533580637822919375568597578749989612944467512360 : Int) * 2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 - (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607) * (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) = (9938429718180595743051521629828157132537570078537424517176211547696999686072522270795025173741326136243479588157919296553303337950911155144471036321721380705 : Int) * 293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 * 2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) = N3.frac (9938429718180595743051521629828157132537570078537424517176211547696999686072522270795025173741326136243479588157919296553303337950911155144471036321721380705) (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G004082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9938429718180595743051521629828157132537570078537424517176211547696999686072522270795025173741326136243479588157919296553303337950911155144471036321721380705 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) * (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Int) = (190454110529073720010042752928743757009782719971828695688597478883953479887398442428514885232975495753328922378098447172290039571436320957736357392244778922724941422502217173 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogK : Rat) * L2.lo)) = N3.frac (190454110529073720010042752928743757009782719971828695688597478883953479887398442428514885232975495753328922378098447172290039571436320957736357392244778922724941422502217173) (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((15592055808623135531002122907294375841241773582946739298476611712623726352481576386791533580637822919375568597578749989612944467512360 : Int) * 2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 + (15663783170030048642678557743726473064767962865409382246553886196813753649636069864530137323586134692702008062330519850831467947998046875 : Int) * 293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607) * (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) = (9938429718180595745463744238012784623510067971071301369150477828970044552041820745104343235785280895381120735990184039229412579549811212172517100313420599455 : Int) * 293843450140352231162226924024076354954001781343564957529251117440920542840151988040422879702432937728511534505477919907473904983139607 * 2432426239721608239441538946291553806177934571895391496036446280245464295037626572806634409564813530988240100229923009610697387401907326842124179772536782848 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) = N3.frac (9938429718180595745463744238012784623510067971071301369150477828970044552041820745104343235785280895381120735990184039229412579549811212172517100313420599455) (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159430069206 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((9938429718180595745463744238012784623510067971071301369150477828970044552041820745104343235785280895381120735990184039229412579549811212172517100313420599455 : Int) * 1159430069206 + (1 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) * (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) = (9938429718342137890551311526686371402289470807696494999255611196347934153677687489889369763056064817855628470924860719864267389002957806460644593877234061471 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 * 1159430069206 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) / q11EdgeS001G004082F00LogDown)) = N3.frac (9938429718342137890551311526686371402289470807696494999255611196347934153677687489889369763056064817855628470924860719864267389002957806460644593877234061471) (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G004082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9938429718342137890551311526686371402289470807696494999255611196347934153677687489889369763056064817855628470924860719864267389002957806460644593877234061471 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296) * (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Int) = (190454110529150749308854513048293463360616086473518806568164864812469281270984174082601497381960610051162594630456127182594131747017851941916924491837633076008313674741185067 : Int) * 187296820458563834436998498864449643075700962035945145194806363578900750717897246106110849536490641886094487717704071740023698829946864166843561842485332279296 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) / q11EdgeS001G004082F00LogDown)) + ((q11EdgeS001G004082F00LogK : Rat) * L2.hi)) = N3.frac (190454110529150749308854513048293463360616086473518806568164864812469281270984174082601497381960610051162594630456127182594131747017851941916924491837633076008313674741185067) (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344712944214 : Int) * 89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 ≤ (190454110529073720010042752928743757009782719971828695688597478883953479887398442428514885232975495753328922378098447172290039571436320957736357392244778922724941422502217173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74702382825409123698961497753532461958344413431261548797461115871738487238407828490245962801142800977734738793878947134276114233338304990688095689221788969661758854290997248 rfl
  have hInt114 : (190454110529073720010042752928743757009782719971828695688597478883953479887398442428514885232975495753328922378098447172290039571436320957736357392244778922724941422502217173 : Int) * 1099511627776 < ((2344712944214 : Int)+1) * 89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14607700782533378531205175365273253161828545913576185994679064515234298099944969068591379240106780304925978082009911536923540741573796834474582954236259030338241145709002751 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogK : Rat) * L2.lo))) = N3.frac (2344712944214) 1099511627776 := root129_rdn_cert (2344712944214 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344712944216 : Int)-1) * 89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 < (190454110529150749308854513048293463360616086473518806568164864812469281270984174082601497381960610051162594630456127182594131747017851941916924491837633076008313674741185067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70086908940428893126532814582326483245455922401487414948926890488226480532754917351209068764405468388551023822378929190670791076980840345655593980126581023480608524433620991 rfl
  have hInt118 : (190454110529150749308854513048293463360616086473518806568164864812469281270984174082601497381960610051162594630456127182594131747017851941916924491837633076008313674741185067 : Int) * 1099511627776 ≤ (2344712944216 : Int) * 89310083607942502230166673118805715120172959344837734792140180386972785338352797558837342041249581282660716875888858671199654974912101825162678643458048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19223174667513609103633858536479231874717036943350319843213289898746304805597880207628273276844112894109693053509929480528863897931261479507084663331466976519391475566379008 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) / q11EdgeS001G004082F00LogDown)) + ((q11EdgeS001G004082F00LogK : Rat) * L2.hi))) = N3.frac (2344712944216) 1099511627776 := root129_rup_cert (2344712944216 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G004082F00LogPositive.lo = N3.frac (1172356472107) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G004082F00LogPositive.hi = N3.frac (293089118027) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344712944214 : Int) * 549755813888 = (1172356472107 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogK : Rat) * L2.lo))) = q11EdgeS001G004082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344712944216 : Int) * 137438953472 = (293089118027 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082F00LogY * q11EdgeS001G004082F00LogP6) / ((1 : Rat) - (q11EdgeS001G004082F00LogY ^ 2))))) + ((q11EdgeS001G004082F00LogUp - q11EdgeS001G004082F00LogDown) / q11EdgeS001G004082F00LogDown)) + ((q11EdgeS001G004082F00LogK : Rat) * L2.hi))) = q11EdgeS001G004082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G004082F00LogValue : QI := ⟨((1172356472107 : Rat) / 549755813888), ((293089118027 : Rat) / 137438953472)⟩
theorem q11EdgeS001G004082F00LogValue_exact : logI q11EdgeS001G004082F00LogArgument = q11EdgeS001G004082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082F00LogArgument q11EdgeS001G004082F00LogK q11EdgeS001G004082F00LogPositive q11EdgeS001G004082F00LogValue q11EdgeS001G004082F00LogK_exact q11EdgeS001G004082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00LogArgument = N3.frac (825746620823898519161587979541551362725321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (825746620823898519161587979541551362725321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 825746620823898519161587979541551362725320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F00LogPositive.lo = N3.frac (1172356472107) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G004082F00LogPositive.hi = N3.frac (293089118027) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G004082F00LogValue.lo = N3.frac (1172356472107) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G004082F00LogValue.hi = N3.frac (293089118027) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1172356472107 : Int) * 549755813888 = (1172356472107 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G004082F00LogPositive.lo = q11EdgeS001G004082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (293089118027 : Int) * 137438953472 = (293089118027 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G004082F00LogPositive.hi = q11EdgeS001G004082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082F00AtanMagnitude : Rat := ((302792480127669024287 : Rat) / 8144845862500000000)
def q11EdgeS001G004082F00AtanReduced : Rat := ((8144845862500000000 : Rat) / 302792480127669024287)
def q11EdgeS001G004082F00AtanRatio : Rat := ((8144845862500000000 : Rat) / 302792480127669024287)
def q11EdgeS001G004082F00AtanDown : Rat := ((3696984453 : Rat) / 137438953472)
def q11EdgeS001G004082F00AtanUp : Rat := ((29575875625 : Rat) / 1099511627776)
def q11EdgeS001G004082F00AtanIndex : Nat := 0
theorem q11EdgeS001G004082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082F00AtanArgument = q11EdgeS001G004082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082F00AtanArgument = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (0 : Int) * 8144845862500000000 ≤ (302792480127669024287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302792480127669024287 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082F00AtanMagnitude = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302792480127669024287 : Int) * 8144845862500000000 = (302792480127669024287 : Int) * 8144845862500000000 := rfl
  have hBridge11 : q11EdgeS001G004082F00AtanArgument = q11EdgeS001G004082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082F00AtanMagnitude = q11EdgeS001G004082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G004082F00AtanMagnitude = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (1 : Int) * 8144845862500000000 < (302792480127669024287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294647634265169024286 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8144845862500000000 * (302792480127669024287 : Int) = (8144845862500000000 : Int) * 1 * (302792480127669024287 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082F00AtanMagnitude) = N3.frac (8144845862500000000) (302792480127669024287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082F00AtanReduced = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hInt14 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8144845862500000000 : Int) * 302792480127669024287 = (8144845862500000000 : Int) * 302792480127669024287 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082F00AtanMagnitude) = q11EdgeS001G004082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082F00AtanIndex_exact : atIdx q11EdgeS001G004082F00AtanReduced = q11EdgeS001G004082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G004082F00AtanReduced = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (302792480127669024287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 302792480127669024286 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8144845862500000000 : Int) * 8 < (1 : Int) * 302792480127669024287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237633713227669024286 rfl
  have hBridge13 : q11EdgeS001G004082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082F00AtanIndex]
theorem q11EdgeS001G004082F00AtanRatio_exact : (q11EdgeS001G004082F00AtanReduced - (q11EdgeS001G004082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082F00AtanReduced * ((q11EdgeS001G004082F00AtanIndex : Rat) / 4)) = q11EdgeS001G004082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G004082F00AtanReduced = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8144845862500000000 : Int) * 1 - (0 : Int) * 302792480127669024287) * (302792480127669024287 : Int) = (8144845862500000000 : Int) * 302792480127669024287 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082F00AtanReduced - ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8144845862500000000) (302792480127669024287) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8144845862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 302792480127669024287 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082F00AtanReduced * ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082F00AtanReduced * ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8144845862500000000 : Int) * 1 * (302792480127669024287 : Int) = (8144845862500000000 : Int) * 302792480127669024287 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F00AtanReduced - ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F00AtanReduced * ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8144845862500000000) (302792480127669024287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082F00AtanRatio = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hInt35 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (302792480127669024287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8144845862500000000 : Int) * 302792480127669024287 = (8144845862500000000 : Int) * 302792480127669024287 := rfl
  have hBridge38 : ((q11EdgeS001G004082F00AtanReduced - ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082F00AtanReduced * ((q11EdgeS001G004082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082F00AtanDown_exact : rdn q11EdgeS001G004082F00AtanRatio = q11EdgeS001G004082F00AtanDown := by
  have hBridge1 : q11EdgeS001G004082F00AtanRatio = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hInt2 : 0 < (302792480127669024287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29575875624 : Int) * 302792480127669024287 ≤ (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123562973450252719912 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 < ((29575875624 : Int)+1) * 302792480127669024287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179229506677416304374 rfl
  have hBridge5 : (rdn q11EdgeS001G004082F00AtanRatio) = N3.frac (29575875624) 1099511627776 := root129_rdn_cert (29575875624 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29575875624 : Int) * 137438953472 = (3696984453 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082F00AtanRatio) = q11EdgeS001G004082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082F00AtanUp_exact : rup q11EdgeS001G004082F00AtanRatio = q11EdgeS001G004082F00AtanUp := by
  have hBridge1 : q11EdgeS001G004082F00AtanRatio = N3.frac (8144845862500000000) (302792480127669024287) := rfl
  have hInt2 : 0 < (302792480127669024287 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29575875625 : Int)-1) * 302792480127669024287 < (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123562973450252719911 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 ≤ (29575875625 : Int) * 302792480127669024287 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179229506677416304375 rfl
  have hBridge5 : (rup q11EdgeS001G004082F00AtanRatio) = N3.frac (29575875625) 1099511627776 := root129_rup_cert (29575875625 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082F00AtanUp = N3.frac (29575875625) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29575875625 : Int) * 1099511627776 = (29575875625 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082F00AtanRatio) = q11EdgeS001G004082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082F00AtanH0 : Rat := ((925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333 : Rat) / (385 * 2 ^ 370))
def q11EdgeS001G004082F00AtanH1 : Rat := ((48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS001G004082F00AtanH2 : Rat := ((518710900410765313811828498308857086790387557882860926430621670977733 : Rat) / (385 * 2 ^ 222))
def q11EdgeS001G004082F00AtanH3 : Rat := ((3922723628253527816526379712840794135283176215 : Rat) / (77 * 2 ^ 148))
def q11EdgeS001G004082F00AtanH4 : Rat := ((207661115999852876019743 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G004082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082F00AtanP1 : Rat := ((13667694045723709209 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G004082F00AtanP2 : Rat := ((186805860527511334117845675829191405681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G004082F00AtanP3 : Rat := ((2553205347638160341551414222112600619429797400959994616329 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G004082F00AtanP4 : Rat := ((34896429527424017137531213263896042625160413735877844408910946605232719073761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G004082F00AtanP5 : Rat := ((476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G004082F00AtanP6 : Rat := ((6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G004082F00AtanH6_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 6 0 = q11EdgeS001G004082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082F00AtanH5_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 5 1 = q11EdgeS001G004082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13667694045723709209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH6)) = q11EdgeS001G004082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 5 0 q11EdgeS001G004082F00AtanH6 q11EdgeS001G004082F00AtanH5 q11EdgeS001G004082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f7cd5c57aadab55 : q11EdgeS001G004082F00AtanH4 = N3.frac (207661115999852876019743) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanH4_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 4 2 = q11EdgeS001G004082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH4 = N3.frac (207661115999852876019743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5f7cd5c57aadab55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13667694045723709209 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-13667694045723709209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH5) = N3.frac (-13667694045723709209) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-13667694045723709209 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207661115999852876019743 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH5)) = N3.frac (207661115999852876019743) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207661115999852876019743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207661115999852876019743 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH5)) = q11EdgeS001G004082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 4 1 q11EdgeS001G004082F00AtanH5 q11EdgeS001G004082F00AtanH4 q11EdgeS001G004082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8c18d15b4e26354 : q11EdgeS001G004082F00AtanH3 = N3.frac (3922723628253527816526379712840794135283176215) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanH3_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 3 3 = q11EdgeS001G004082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH3 = N3.frac (3922723628253527816526379712840794135283176215) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a8c18d15b4e26354
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH4 = N3.frac (207661115999852876019743) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5f7cd5c57aadab55
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13667694045723709209 : Int) * (207661115999852876019743 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-315360955408836626272386163616784252768143 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH4) = N3.frac (-315360955408836626272386163616784252768143) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-315360955408836626272386163616784252768143 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922723628253527816526379712840794135283176215 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH4)) = N3.frac (3922723628253527816526379712840794135283176215) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922723628253527816526379712840794135283176215 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922723628253527816526379712840794135283176215 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH4)) = q11EdgeS001G004082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 3 2 q11EdgeS001G004082F00AtanH4 q11EdgeS001G004082F00AtanH3 q11EdgeS001G004082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_97eb38ee6ad342e5 : q11EdgeS001G004082F00AtanH2 = N3.frac (518710900410765313811828498308857086790387557882860926430621670977733) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanH2_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 2 4 = q11EdgeS001G004082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH2 = N3.frac (518710900410765313811828498308857086790387557882860926430621670977733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_97eb38ee6ad342e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH3 = N3.frac (3922723628253527816526379712840794135283176215) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_a8c18d15b4e26354
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13667694045723709209 : Int) * (3922723628253527816526379712840794135283176215 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-53614586376900447102308423254160735425494450209018766124565263935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH3) = N3.frac (-53614586376900447102308423254160735425494450209018766124565263935) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-53614586376900447102308423254160735425494450209018766124565263935 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518710900410765313811828498308857086790387557882860926430621670977733 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH3)) = N3.frac (518710900410765313811828498308857086790387557882860926430621670977733) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518710900410765313811828498308857086790387557882860926430621670977733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518710900410765313811828498308857086790387557882860926430621670977733 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH3)) = q11EdgeS001G004082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 2 3 q11EdgeS001G004082F00AtanH3 q11EdgeS001G004082F00AtanH2 q11EdgeS001G004082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ac59cb65e51fe0b1 : q11EdgeS001G004082F00AtanH1 = N3.frac (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanH1_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 1 5 = q11EdgeS001G004082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH1 = N3.frac (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac59cb65e51fe0b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH2 = N3.frac (518710900410765313811828498308857086790387557882860926430621670977733) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_97eb38ee6ad342e5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13667694045723709209 : Int) * (518710900410765313811828498308857086790387557882860926430621670977733 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-7089581884996200988914437357240653753235788988092786820057837913794423054581538406043197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH2) = N3.frac (-7089581884996200988914437357240653753235788988092786820057837913794423054581538406043197) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-7089581884996200988914437357240653753235788988092786820057837913794423054581538406043197 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH2)) = N3.frac (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH2)) = q11EdgeS001G004082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 1 4 q11EdgeS001G004082F00AtanH2 q11EdgeS001G004082F00AtanH1 q11EdgeS001G004082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1959b0d1f1e42ea1 : q11EdgeS001G004082F00AtanH0 = N3.frac (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanH0_exact : hsum (-q11EdgeS001G004082F00AtanDown ^ 2) 0 6 = q11EdgeS001G004082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge8 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (-13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082F00AtanH0 = N3.frac (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1959b0d1f1e42ea1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082F00AtanH1 = N3.frac (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ac59cb65e51fe0b1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13667694045723709209 : Int) * (48994909434893582847867731065278940039041250855622312670471956048848416756391544877319869769 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-223215810651355801550223133556860266007131306962917736810143532711281723925935262219921836746463330198502000907 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH1) = N3.frac (-223215810651355801550223133556860266007131306962917736810143532711281723925935262219921836746463330198502000907) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-223215810651355801550223133556860266007131306962917736810143532711281723925935262219921836746463330198502000907 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH1)) = N3.frac (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082F00AtanDown ^ 2)) * q11EdgeS001G004082F00AtanH1)) = q11EdgeS001G004082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082F00AtanDown ^ 2) 0 5 q11EdgeS001G004082F00AtanH1 q11EdgeS001G004082F00AtanH0 q11EdgeS001G004082F00AtanH1_exact hBridge33
theorem q11EdgeS001G004082F00AtanP0_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a701bbe0d45467ba : q11EdgeS001G004082F00AtanP1 = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP1_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP1 = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a701bbe0d45467ba
  have hBridge2 : q11EdgeS001G004082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP0 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13667694045723709209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (13667694045723709209 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP0 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 0 q11EdgeS001G004082F00AtanP0 q11EdgeS001G004082F00AtanP1 q11EdgeS001G004082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af5b3436bf181f17 : q11EdgeS001G004082F00AtanP2 = N3.frac (186805860527511334117845675829191405681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP2_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP2 = N3.frac (186805860527511334117845675829191405681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_af5b3436bf181f17
  have hBridge2 : q11EdgeS001G004082F00AtanP1 = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a701bbe0d45467ba
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13667694045723709209 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (186805860527511334117845675829191405681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP1 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (186805860527511334117845675829191405681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (186805860527511334117845675829191405681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (186805860527511334117845675829191405681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP1 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 1 q11EdgeS001G004082F00AtanP1 q11EdgeS001G004082F00AtanP2 q11EdgeS001G004082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f0b3ffc28b6dedb : q11EdgeS001G004082F00AtanP3 = N3.frac (2553205347638160341551414222112600619429797400959994616329) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP3_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP3 = N3.frac (2553205347638160341551414222112600619429797400959994616329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6f0b3ffc28b6dedb
  have hBridge2 : q11EdgeS001G004082F00AtanP2 = N3.frac (186805860527511334117845675829191405681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_af5b3436bf181f17
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (186805860527511334117845675829191405681 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2553205347638160341551414222112600619429797400959994616329 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP2 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (2553205347638160341551414222112600619429797400959994616329) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2553205347638160341551414222112600619429797400959994616329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2553205347638160341551414222112600619429797400959994616329 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP2 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 2 q11EdgeS001G004082F00AtanP2 q11EdgeS001G004082F00AtanP3 q11EdgeS001G004082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f21036440225203 : q11EdgeS001G004082F00AtanP4 = N3.frac (34896429527424017137531213263896042625160413735877844408910946605232719073761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP4_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP4 = N3.frac (34896429527424017137531213263896042625160413735877844408910946605232719073761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f21036440225203
  have hBridge2 : q11EdgeS001G004082F00AtanP3 = N3.frac (2553205347638160341551414222112600619429797400959994616329) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_6f0b3ffc28b6dedb
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2553205347638160341551414222112600619429797400959994616329 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (34896429527424017137531213263896042625160413735877844408910946605232719073761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP3 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (34896429527424017137531213263896042625160413735877844408910946605232719073761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34896429527424017137531213263896042625160413735877844408910946605232719073761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (34896429527424017137531213263896042625160413735877844408910946605232719073761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP3 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 3 q11EdgeS001G004082F00AtanP3 q11EdgeS001G004082F00AtanP4 q11EdgeS001G004082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d7c0cdc948bd051b : q11EdgeS001G004082F00AtanP5 = N3.frac (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP5_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP5 = N3.frac (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d7c0cdc948bd051b
  have hBridge2 : q11EdgeS001G004082F00AtanP4 = N3.frac (34896429527424017137531213263896042625160413735877844408910946605232719073761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2f21036440225203
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34896429527424017137531213263896042625160413735877844408910946605232719073761 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP4 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP4 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 4 q11EdgeS001G004082F00AtanP4 q11EdgeS001G004082F00AtanP5 q11EdgeS001G004082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_109c6158bd10342c : q11EdgeS001G004082F00AtanP6 = N3.frac (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanP6_exact : (q11EdgeS001G004082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G004082F00AtanP6 = N3.frac (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_109c6158bd10342c
  have hBridge2 : q11EdgeS001G004082F00AtanP5 = N3.frac (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_d7c0cdc948bd051b
  have hBridge3 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3696984453 : Int) * (3696984453 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (13667694045723709209 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082F00AtanDown ^ 2) = (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanDown) := pow_two q11EdgeS001G004082F00AtanDown
  have hBridge10 : (q11EdgeS001G004082F00AtanDown ^ 2) = N3.frac (13667694045723709209) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (476953722068990270630829588778782113850995667254078943398013579549450214042715341835035785965049 : Int) * (13667694045723709209 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082F00AtanP5 * (q11EdgeS001G004082F00AtanDown ^ 2)) = N3.frac (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082F00AtanP5 * (q11EdgeS001G004082F00AtanDown ^ 2)) = q11EdgeS001G004082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082F00AtanDown ^ 2) 5 q11EdgeS001G004082F00AtanP5 q11EdgeS001G004082F00AtanP6 q11EdgeS001G004082F00AtanP5_exact hBridge19
def q11EdgeS001G004082F00AtanSeries : QI := ⟨((840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Rat) / (5005 * 2 ^ 481)), ((840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G004082F00AtanShifted : QI := ⟨((840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Rat) / (5005 * 2 ^ 481)), ((840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS001G004082F00AtanPositive : QI := ⟨((920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Rat) / (95462799072265625 * 2 ^ 481)), ((920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS001G004082F00AtanValue : QI := ⟨((848770040391 : Rat) / 549755813888), ((106096255049 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_69a586d69ae46b88 : q11EdgeS001G004082F00AtanSeries.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde79d9042e9bd11 : q11EdgeS001G004082F00AtanSeries.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanSeries_exact : atser q11EdgeS001G004082F00AtanRatio = q11EdgeS001G004082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082F00AtanRatio q11EdgeS001G004082F00AtanDown q11EdgeS001G004082F00AtanUp q11EdgeS001G004082F00AtanH0 q11EdgeS001G004082F00AtanP6 q11EdgeS001G004082F00AtanSeries
    q11EdgeS001G004082F00AtanDown_exact q11EdgeS001G004082F00AtanUp_exact q11EdgeS001G004082F00AtanH0_exact q11EdgeS001G004082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00AtanDown = N3.frac (3696984453) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G004082F00AtanUp = N3.frac (29575875625) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082F00AtanH0 = N3.frac (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1959b0d1f1e42ea1
  have hBridge7 : q11EdgeS001G004082F00AtanP6 = N3.frac (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_109c6158bd10342c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3696984453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3696984453 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3696984453 : Int) * (925666212022104655961598607344671369406581956774653108090832249084146804337257297488908771286464750153111542937333 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3422173594513122605428943816379701665090353330066210565079935336695114224404473197477291667381392990648582743814162054283849 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) = N3.frac (3422173594513122605428943816379701665090353330066210565079935336695114224404473197477291667381392990648582743814162054283849) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3696984453 : Int) * (6518857547208099201992082756148492732542653178247828294851798940187286653322587044018592196447993152580663913436241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) = N3.frac (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat)) = N3.frac (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3422173594513122605428943816379701665090353330066210565079935336695114224404473197477291667381392990648582743814162054283849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) - ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat))) = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3422173594513122605428943816379701665090353330066210565079935336695114224404473197477291667381392990648582743814162054283849 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (24100115003350056305446436578570367791593675959353258987080600620954275665588005095475961993215352508141171316391920783761173 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (840359409827095921782123624841462500570308508449660705424153307302932802789968169092272695084839169825940794381861330297040487651430540725760638613 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) + ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat))) = N3.frac (840359409827095921782123624841462500570308508449660705424153307302932802789968169092272695084839169825940794381861330297040487651430540725760638613) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29575875625 : Int) * 137438953472 - (3696984453 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G004082F00AtanUp - q11EdgeS001G004082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((840359409827095921782123624841462500570308508449660705424153307302932802789968169092272695084839169825940794381861330297040487651430540725760638613 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) + ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F00AtanUp - q11EdgeS001G004082F00AtanDown)) = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082F00AtanSeries.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_69a586d69ae46b88
  have hBridge52 : q11EdgeS001G004082F00AtanSeries.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fde79d9042e9bd11
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) - ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat))) = q11EdgeS001G004082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanH0) + ((q11EdgeS001G004082F00AtanDown * q11EdgeS001G004082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G004082F00AtanUp - q11EdgeS001G004082F00AtanDown)) = q11EdgeS001G004082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_abadf2e40eb0b6a4 : q11EdgeS001G004082F00AtanShifted.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b19a430cb7d59fd : q11EdgeS001G004082F00AtanShifted.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanShifted_exact : atanS q11EdgeS001G004082F00AtanReduced = q11EdgeS001G004082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082F00AtanReduced q11EdgeS001G004082F00AtanRatio q11EdgeS001G004082F00AtanIndex q11EdgeS001G004082F00AtanSeries q11EdgeS001G004082F00AtanShifted
    q11EdgeS001G004082F00AtanIndex_exact q11EdgeS001G004082F00AtanRatio_exact q11EdgeS001G004082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00AtanSeries.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_69a586d69ae46b88
  have hBridge5 : q11EdgeS001G004082F00AtanSeries.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fde79d9042e9bd11
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082F00AtanSeries.lo) = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082F00AtanSeries.hi) = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082F00AtanShifted.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_abadf2e40eb0b6a4
  have hBridge17 : q11EdgeS001G004082F00AtanShifted.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b19a430cb7d59fd
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082F00AtanSeries.lo) = q11EdgeS001G004082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082F00AtanSeries.hi) = q11EdgeS001G004082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2a357672d94ac191 : q11EdgeS001G004082F00AtanPositive.lo = N3.frac (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_602655f0726e01b5 : q11EdgeS001G004082F00AtanPositive.hi = N3.frac (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G004082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082F00AtanPositive_exact : atanP q11EdgeS001G004082F00AtanMagnitude = q11EdgeS001G004082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082F00AtanMagnitude q11EdgeS001G004082F00AtanReduced q11EdgeS001G004082F00AtanShifted q11EdgeS001G004082F00AtanPositive
    q11EdgeS001G004082F00AtanReduced_exact q11EdgeS001G004082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00AtanMagnitude = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (1 : Int) * 8144845862500000000 < (302792480127669024287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294647634265169024286 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082F00AtanShifted.lo = N3.frac (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_abadf2e40eb0b6a4
  have hBridge24 : q11EdgeS001G004082F00AtanShifted.hi = N3.frac (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b19a430cb7d59fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (840359409855516451587588566147707544777179310749973010191653517394408259406367385006394231071148437082365690050858333583285504999534764797254516373 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F00AtanShifted.hi) = N3.frac (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (840359409827095921763566536288882957215114752284161522224626176814230793369916106614137902822336405902424303647085508865771785737808761722264535403 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F00AtanShifted.lo) = N3.frac (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082F00AtanPositive.lo = N3.frac (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a357672d94ac191
  have hBridge46 : q11EdgeS001G004082F00AtanPositive.hi = N3.frac (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_602655f0726e01b5
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082F00AtanShifted.hi) = q11EdgeS001G004082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082F00AtanShifted.lo) = q11EdgeS001G004082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082F00AtanValue_exact : atanI q11EdgeS001G004082F00AtanArgument = q11EdgeS001G004082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082F00AtanArgument q11EdgeS001G004082F00AtanMagnitude q11EdgeS001G004082F00AtanPositive q11EdgeS001G004082F00AtanValue
    q11EdgeS001G004082F00AtanMagnitude_exact q11EdgeS001G004082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00AtanArgument = N3.frac (302792480127669024287) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (0 : Int) * 8144845862500000000 ≤ (302792480127669024287 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 302792480127669024287 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082F00AtanPositive.lo = N3.frac (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2a357672d94ac191
  have hBridge10 : q11EdgeS001G004082F00AtanPositive.hi = N3.frac (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_602655f0726e01b5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1697540080782 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104143052069193926663196752759420513089307034977390376692485914036695103914455148424669448999276176894753127032163174095004450190611514451365268599329765873156096 rfl
  have hInt13 : (920200127827475760226662223718602605328039369896129165510790773877496701300932451114664693844114990775728131661526564607802840881819899082284209470707002463859071 : Int) * 1099511627776 < ((1697540080782 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 491878657156710199239547316725854654767738470700335629245093453903253380612862925942935075454183651125530907325389932121110247009203772870029931400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS001G004082F00AtanPositive.lo) = N3.frac (1697540080782) 1099511627776 := root129_rdn_cert (1697540080782 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1697540080784 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104143055735028278889427709706936360913623216798796272368017732902279992680138437254670642114734095087149023002480952462249492078236586644375747045711621990121471 rfl
  have hInt17 : (920200127828017838816678885263443227252300720524351811491048660337239424234452807945671815574475809647549777529105082481072171043188315001605406067858727826247297 : Int) * 1099511627776 ≤ (1697540080784 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 491878653490875847013316359778338806943422288878929733569561635037668491847179637112933882338725732933135011355072153753865205121578700677019452954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS001G004082F00AtanPositive.hi) = N3.frac (1697540080784) 1099511627776 := root129_rup_cert (1697540080784 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082F00AtanValue.lo = N3.frac (848770040391) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G004082F00AtanValue.hi = N3.frac (106096255049) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697540080782 : Int) * 549755813888 = (848770040391 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082F00AtanPositive.lo) = q11EdgeS001G004082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697540080784 : Int) * 68719476736 = (106096255049 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082F00AtanPositive.hi) = q11EdgeS001G004082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082F00 : EV := ⟨⟨((172038184031 : Rat) / 549755813888), ((172038184033 : Rat) / 549755813888)⟩, ⟨((1172356472107 : Rat) / 1099511627776), ((293089118027 : Rat) / 274877906944)⟩, ⟨((848770040391 : Rat) / 549755813888), ((106096255049 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G004082F00AtU_exact : edge q11EdgeS001G004082F00U q11EdgeS001G004082Y = q11EdgeS001G004082F00 := by
  refine q11Edge082_exact q11EdgeS001G004082F00U q11EdgeS001G004082Y q11EdgeS001G004082F00LogArgument q11EdgeS001G004082F00AtanArgument q11EdgeS001G004082F00LogValue q11EdgeS001G004082F00AtanValue q11EdgeS001G004082F00
    q11EdgeS001G004082F00LogArgument_exact q11EdgeS001G004082F00AtanArgument_exact q11EdgeS001G004082F00LogValue_exact q11EdgeS001G004082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082F00U = N3.frac (908377440383007072861) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (908377440383007072861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 908377440383007072861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082F00LogValue.lo = N3.frac (1172356472107) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G004082F00LogValue.hi = N3.frac (293089118027) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1172356472107 : Int) * (1099511627776 : Int) = (1172356472107 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) = N3.frac (1172356472107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (293089118027 : Int) * (274877906944 : Int) = (293089118027 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) = N3.frac (293089118027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082F00AtanValue.lo = N3.frac (848770040391) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G004082F00AtanValue.hi = N3.frac (106096255049) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1172356472107 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72844844331 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) - (1 : Rat)) = N3.frac (72844844331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (908377440383007072861 : Int) * (72844844331 : Int) * (343997961675896236624125624320000 : Int) = (66170613238492383240231519800991 : Int) * 312864323564914445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) - (1 : Rat))) = N3.frac (66170613238492383240231519800991) (343997961675896236624125624320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (848770040391 : Int) * (1074993630237175739450392576 : Int) = (129620646594236141854453125 : Int) * 62572864712982889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.lo) = N3.frac (129620646594236141854453125) (1074993630237175739450392576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074993630237175739450392576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343997961675896236624125624320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((66170613238492383240231519800991 : Int) * 1074993630237175739450392576 + (129620646594236141854453125 : Int) * 343997961675896236624125624320000) * (343997961675896236624125624320000 : Int) = (107649220148647948633656519800991 : Int) * 343997961675896236624125624320000 * 1074993630237175739450392576 := rfl
  have hBridge57 : ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.lo)) = N3.frac (107649220148647948633656519800991) (343997961675896236624125624320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((293089118027 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (18211211083 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) - (1 : Rat)) = N3.frac (18211211083) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (908377440383007072861 : Int) * (18211211083 : Int) * (85999490418974059156031406080000 : Int) = (16542653309850190170153631718463 : Int) * 312864323564914445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) - (1 : Rat))) = N3.frac (16542653309850190170153631718463) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (106096255049 : Int) * (134374203779646967431299072 : Int) = (16202580824298607214296875 : Int) * 62572864712982889 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.hi) = N3.frac (16202580824298607214296875) (134374203779646967431299072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134374203779646967431299072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85999490418974059156031406080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((16542653309850190170153631718463 : Int) * 134374203779646967431299072 + (16202580824298607214296875 : Int) * 85999490418974059156031406080000) * (85999490418974059156031406080000 : Int) = (26912305037401298787303631718463 : Int) * 85999490418974059156031406080000 * 134374203779646967431299072 := rfl
  have hBridge77 : ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.hi)) = N3.frac (26912305037401298787303631718463) (85999490418974059156031406080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343997961675896236624125624320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (344076368062 : Int) * 343997961675896236624125624320000 ≤ (107649220148647948633656519800991 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283438821351622522808931520086016 rfl
  have hInt80 : (107649220148647948633656519800991 : Int) * 1099511627776 < ((344076368062 : Int)+1) * 343997961675896236624125624320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60559140324273713815194104233983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.lo))) = N3.frac (344076368062) 1099511627776 := root129_rdn_cert (344076368062 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85999490418974059156031406080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((344076368066 : Int)-1) * 85999490418974059156031406080000 < (26912305037401298787303631718463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75987152707005569642118447628287 rfl
  have hInt84 : (26912305037401298787303631718463 : Int) * 1099511627776 ≤ (344076368066 : Int) * 85999490418974059156031406080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10012337711968489513912958451712 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.hi))) = N3.frac (344076368066) 1099511627776 := root129_rup_cert (344076368066 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082F00.g.lo = N3.frac (172038184031) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (344076368062 : Int) * 549755813888 = (172038184031 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.lo))) = q11EdgeS001G004082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082F00.g.hi = N3.frac (172038184033) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (344076368066 : Int) * 549755813888 = (172038184033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082F00AtanValue.hi))) = q11EdgeS001G004082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082F00.l.lo = N3.frac (1172356472107) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1172356472107 : Int) * 1099511627776 = (1172356472107 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.lo) = q11EdgeS001G004082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082F00.l.hi = N3.frac (293089118027) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (293089118027 : Int) * 274877906944 = (293089118027 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082F00LogValue.hi) = q11EdgeS001G004082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082F00.a.lo = N3.frac (848770040391) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848770040391 : Int) * 549755813888 = (848770040391 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G004082F00AtanValue.lo = q11EdgeS001G004082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082F00.a.hi = N3.frac (106096255049) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106096255049 : Int) * 68719476736 = (106096255049 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G004082F00AtanValue.hi = q11EdgeS001G004082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082F00_exact : edge (q11EdgeS001G004082X + frequencyEdge 0) q11EdgeS001G004082Y = q11EdgeS001G004082F00 := by
  rw [q11EdgeS001G004082F00U_exact]
  exact q11EdgeS001G004082F00AtU_exact

end Li2Lean.P0.Q11Data
end
