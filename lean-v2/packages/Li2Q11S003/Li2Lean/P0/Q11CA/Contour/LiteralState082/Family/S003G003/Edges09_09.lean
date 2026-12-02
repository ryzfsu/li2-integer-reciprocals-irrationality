/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G003.Coordinates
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
def q11EdgeS003G003082F00U : Rat := ((909236703913821347469 : Rat) / 315320765905721405000)
def q11EdgeS003G003082F00LogArgument : Rat := ((831334002021005534280187614504058832705961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082F00AtanArgument : Rat := ((303078901304607115823 : Rat) / 22663279837500000000)
theorem q11EdgeS003G003082F00U_exact : q11EdgeS003G003082X + frequencyEdge 0 = q11EdgeS003G003082F00U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 2 + (1 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (909236703913821347469 : Int) * 315320765905721405000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G003082X + frequencyEdge 0) = N3.frac (909236703913821347469) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082F00U = N3.frac (909236703913821347469) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (909236703913821347469 : Int) * 315320765905721405000 = (909236703913821347469 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X + frequencyEdge 0) = q11EdgeS003G003082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082F00LogArgument_exact : q11EdgeS003G003082F00U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082F00LogArgument := by
  have hBridge1 : q11EdgeS003G003082F00U = N3.frac (909236703913821347469) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (909236703913821347469 : Int) * (909236703913821347469 : Int) * (99427185411370758423280913475174025000000 : Int) = (826711383744070028042531364504058832705961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082F00U * q11EdgeS003G003082F00U) = N3.frac (826711383744070028042531364504058832705961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00U ^ 2) = (q11EdgeS003G003082F00U * q11EdgeS003G003082F00U) := pow_two q11EdgeS003G003082F00U
  have hBridge8 : (q11EdgeS003G003082F00U ^ 2) = N3.frac (826711383744070028042531364504058832705961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt10 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13597967902500000 : Int) * (13597967902500000 : Int) * (3977087416454830336931236539006961 : Int) = (184904731077420249506250000000000 : Int) * 63064153181144281 * 63064153181144281 := rfl
  have hBridge14 : (q11EdgeS003G003082Y * q11EdgeS003G003082Y) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G003082Y ^ 2) = (q11EdgeS003G003082Y * q11EdgeS003G003082Y) := pow_two q11EdgeS003G003082Y
  have hBridge16 : (q11EdgeS003G003082Y ^ 2) = N3.frac (184904731077420249506250000000000) (3977087416454830336931236539006961) := hBridge15.trans hBridge14
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3977087416454830336931236539006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((826711383744070028042531364504058832705961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082F00U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082F00LogArgument = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 = (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082F00U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082F00AtanArgument_exact : q11EdgeS003G003082F00U / q11EdgeS003G003082Y = q11EdgeS003G003082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G003082F00U = N3.frac (909236703913821347469) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (909236703913821347469 : Int) * 63064153181144281 * (22663279837500000000 : Int) = (303078901304607115823 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082F00U / q11EdgeS003G003082Y) = N3.frac (303078901304607115823) (22663279837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082F00AtanArgument = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hInt10 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303078901304607115823 : Int) * 22663279837500000000 = (303078901304607115823 : Int) * 22663279837500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082F00U / q11EdgeS003G003082Y) = q11EdgeS003G003082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082F00LogK : Int := 3
def q11EdgeS003G003082F00LogDown : Rat := ((143644913047 : Rat) / 137438953472)
def q11EdgeS003G003082F00LogUp : Rat := ((1149159304377 : Rat) / 1099511627776)
def q11EdgeS003G003082F00LogY : Rat := ((6205959575 : Rat) / 281083866519)
theorem q11EdgeS003G003082F00LogK_exact : logRed q11EdgeS003G003082F00LogArgument = q11EdgeS003G003082F00LogK := by
  have hBridge1 : q11EdgeS003G003082F00LogArgument = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (13844790247937632365091872520980098039641 : Int) * 831334002021005534280187614504058832705961 + (-115759536351545033815139946664777913825819 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082F00LogArgument.num = (831334002021005534280187614504058832705961 : Int) ∧ q11EdgeS003G003082F00LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (13844790247937632365091872520980098039641) (-115759536351545033815139946664777913825819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 831334002021005534280187614504058832705961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (831334002021005534280187614504058832705961 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 831334002021005534280187614504058832705961 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (795417483290966067386247307801392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (831334002021005534280187614504058832705961 : Int) * 1 * (795417483290966067386247307801392200000000 : Int) = (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082F00LogArgument / pow2z (3 : Int)) = N3.frac (831334002021005534280187614504058832705961) (795417483290966067386247307801392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (795417483290966067386247307801392200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795417483290966067386247307801392199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (831334002021005534280187614504058832705961 : Int) * 3 ≤ (4 : Int) * 795417483290966067386247307801392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687667927100847666704426387693392301882117 rfl
  have hBridge42 : (q11EdgeS003G003082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (795417483290966067386247307801392200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795417483290966067386247307801392199999999 rfl
  have hInt45 : (2 : Int) * 795417483290966067386247307801392200000000 ≤ (831334002021005534280187614504058832705961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903167039481084468068068227909392098117883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G003082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 831334002021005534280187614504058832705961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G003082F00LogDown_exact : rdn (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK) = q11EdgeS003G003082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogArgument = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795417483290966067386247307801392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (831334002021005534280187614504058832705961 : Int) * 1 * (795417483290966067386247307801392200000000 : Int) = (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK) = N3.frac (831334002021005534280187614504058832705961) (795417483290966067386247307801392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795417483290966067386247307801392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1149159304376 : Int) * 795417483290966067386247307801392200000000 ≤ (831334002021005534280187614504058832705961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497099538113355747881495591049378688372736 rfl
  have hInt18 : (831334002021005534280187614504058832705961 : Int) * 1099511627776 < ((1149159304376 : Int)+1) * 795417483290966067386247307801392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298317945177610319504751716752013511627263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK)) = N3.frac (1149159304376) 1099511627776 := root129_rdn_cert (1149159304376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F00LogDown = N3.frac (143644913047) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149159304376 : Int) * 137438953472 = (143644913047 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK)) = q11EdgeS003G003082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F00LogUp_exact : rup (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK) = q11EdgeS003G003082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G003082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G003082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogArgument = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (795417483290966067386247307801392200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (831334002021005534280187614504058832705961 : Int) * 1 * (795417483290966067386247307801392200000000 : Int) = (831334002021005534280187614504058832705961 : Int) * 99427185411370758423280913475174025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK) = N3.frac (831334002021005534280187614504058832705961) (795417483290966067386247307801392200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (795417483290966067386247307801392200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1149159304377 : Int)-1) * 795417483290966067386247307801392200000000 < (831334002021005534280187614504058832705961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497099538113355747881495591049378688372735 rfl
  have hInt18 : (831334002021005534280187614504058832705961 : Int) * 1099511627776 ≤ (1149159304377 : Int) * 795417483290966067386247307801392200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298317945177610319504751716752013511627264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK)) = N3.frac (1149159304377) 1099511627776 := root129_rup_cert (1149159304377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082F00LogUp = N3.frac (1149159304377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1149159304377 : Int) * 1099511627776 = (1149159304377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082F00LogArgument / pow2z q11EdgeS003G003082F00LogK)) = q11EdgeS003G003082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082F00LogY_exact : logCoordinate q11EdgeS003G003082F00LogDown = q11EdgeS003G003082F00LogY := by
  have hBridge1 : q11EdgeS003G003082F00LogDown = N3.frac (143644913047) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((143644913047 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (6205959575 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082F00LogDown - (1 : Rat)) = N3.frac (6205959575) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((143644913047 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (281083866519 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082F00LogDown + (1 : Rat)) = N3.frac (281083866519) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6205959575 : Int) * 137438953472 * (281083866519 : Int) = (6205959575 : Int) * 137438953472 * (281083866519 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082F00LogDown - (1 : Rat)) / (q11EdgeS003G003082F00LogDown + (1 : Rat))) = N3.frac (6205959575) (281083866519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082F00LogDown = ((q11EdgeS003G003082F00LogDown - (1 : Rat)) / (q11EdgeS003G003082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082F00LogDown = N3.frac (6205959575) (281083866519) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt23 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6205959575 : Int) * 281083866519 = (6205959575 : Int) * 281083866519 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082F00LogDown = q11EdgeS003G003082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082F00LogH0 : Rat := ((8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076 : Rat) / 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951)
def q11EdgeS003G003082F00LogH1 : Rat := ((37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397 : Rat) / 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191)
def q11EdgeS003G003082F00LogH2 : Rat := ((1406998788013779025734302385250890552620372330712766951899225540282656 : Rat) / 7032544340010595378144701410534538583297058585837127332630261862085155)
def q11EdgeS003G003082F00LogH3 : Rat := ((2544118232761626406313362633215786484542876853 : Rat) / 17802075427856664737815053926722428415501080471)
def q11EdgeS003G003082F00LogH4 : Rat := ((10733779822199998871316 : Rat) / 96565504465553455661219)
def q11EdgeS003G003082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F00LogP1 : Rat := ((38513934246534180625 : Rat) / 79008140017271009177361)
def q11EdgeS003G003082F00LogP2 : Rat := ((1483323131146358383449759716440125390625 : Rat) / 6242286188988700622350733195084487885954924321)
def q11EdgeS003G003082F00LogP3 : Rat := ((57128609539334043859807619051219776791954123799992431640625 : Rat) / 493191421247496299246511527492032575971482030695071267483161221496881)
def q11EdgeS003G003082F00LogP4 : Rat := ((2200247511393836712195013103981304835784660433260538716327488484472808837890625 : Rat) / 38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041)
def q11EdgeS003G003082F00LogP5 : Rat := ((84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625 : Rat) / 3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801)
def q11EdgeS003G003082F00LogP6 : Rat := ((3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625 : Rat) / 243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161)
theorem q11EdgeS003G003082F00LogH6_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 6 0 = q11EdgeS003G003082F00LogH6 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082F00LogH5_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 5 1 = q11EdgeS003G003082F00LogH5 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79008140017271009177361 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH6)) = q11EdgeS003G003082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 5 0 q11EdgeS003G003082F00LogH6 q11EdgeS003G003082F00LogH5 q11EdgeS003G003082F00LogH6_exact hBridge32
theorem q11EdgeS003G003082F00LogH4_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 4 2 = q11EdgeS003G003082F00LogH4 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH4 = N3.frac (10733779822199998871316) (96565504465553455661219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (869089540189981100950971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (1 : Int) * (869089540189981100950971 : Int) = (38513934246534180625 : Int) * 79008140017271009177361 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH5) = N3.frac (38513934246534180625) (869089540189981100950971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (869089540189981100950971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96565504465553455661219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 869089540189981100950971 + (38513934246534180625 : Int) * 9) * (96565504465553455661219 : Int) = (10733779822199998871316 : Int) * 9 * 869089540189981100950971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH5)) = N3.frac (10733779822199998871316) (96565504465553455661219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96565504465553455661219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96565504465553455661219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10733779822199998871316 : Int) * 96565504465553455661219 = (10733779822199998871316 : Int) * 96565504465553455661219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH5)) = q11EdgeS003G003082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 4 1 q11EdgeS003G003082F00LogH5 q11EdgeS003G003082F00LogH4 q11EdgeS003G003082F00LogH5_exact hBridge32
theorem q11EdgeS003G003082F00LogH3_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 3 3 = q11EdgeS003G003082F00LogH3 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH3 = N3.frac (2544118232761626406313362633215786484542876853) (17802075427856664737815053926722428415501080471) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH4 = N3.frac (10733779822199998871316) (96565504465553455661219) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96565504465553455661219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2543153632550952105402150560960346916500154353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (10733779822199998871316 : Int) * (2543153632550952105402150560960346916500154353 : Int) = (137800030096328701601724607919938291817500 : Int) * 79008140017271009177361 * 96565504465553455661219 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH4) = N3.frac (137800030096328701601724607919938291817500) (2543153632550952105402150560960346916500154353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2543153632550952105402150560960346916500154353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17802075427856664737815053926722428415501080471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2543153632550952105402150560960346916500154353 + (137800030096328701601724607919938291817500 : Int) * 7) * (17802075427856664737815053926722428415501080471 : Int) = (2544118232761626406313362633215786484542876853 : Int) * 7 * 2543153632550952105402150560960346916500154353 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH4)) = N3.frac (2544118232761626406313362633215786484542876853) (17802075427856664737815053926722428415501080471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17802075427856664737815053926722428415501080471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17802075427856664737815053926722428415501080471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2544118232761626406313362633215786484542876853 : Int) * 17802075427856664737815053926722428415501080471 = (2544118232761626406313362633215786484542876853 : Int) * 17802075427856664737815053926722428415501080471 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH4)) = q11EdgeS003G003082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 3 2 q11EdgeS003G003082F00LogH4 q11EdgeS003G003082F00LogH3 q11EdgeS003G003082F00LogH4_exact hBridge32
theorem q11EdgeS003G003082F00LogH2_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 2 4 = q11EdgeS003G003082F00LogH2 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH2 = N3.frac (1406998788013779025734302385250890552620372330712766951899225540282656) (7032544340010595378144701410534538583297058585837127332630261862085155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH3 = N3.frac (2544118232761626406313362633215786484542876853) (17802075427856664737815053926722428415501080471) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17802075427856664737815053926722428415501080471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1406508868002119075628940282106907716659411717167425466526052372417031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (2544118232761626406313362633215786484542876853 : Int) * (1406508868002119075628940282106907716659411717167425466526052372417031 : Int) = (97984002331990021072420628796567192192122709068297074634633573125 : Int) * 79008140017271009177361 * 17802075427856664737815053926722428415501080471 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH3) = N3.frac (97984002331990021072420628796567192192122709068297074634633573125) (1406508868002119075628940282106907716659411717167425466526052372417031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1406508868002119075628940282106907716659411717167425466526052372417031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7032544340010595378144701410534538583297058585837127332630261862085155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1406508868002119075628940282106907716659411717167425466526052372417031 + (97984002331990021072420628796567192192122709068297074634633573125 : Int) * 5) * (7032544340010595378144701410534538583297058585837127332630261862085155 : Int) = (1406998788013779025734302385250890552620372330712766951899225540282656 : Int) * 5 * 1406508868002119075628940282106907716659411717167425466526052372417031 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH3)) = N3.frac (1406998788013779025734302385250890552620372330712766951899225540282656) (7032544340010595378144701410534538583297058585837127332630261862085155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7032544340010595378144701410534538583297058585837127332630261862085155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7032544340010595378144701410534538583297058585837127332630261862085155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1406998788013779025734302385250890552620372330712766951899225540282656 : Int) * 7032544340010595378144701410534538583297058585837127332630261862085155 = (1406998788013779025734302385250890552620372330712766951899225540282656 : Int) * 7032544340010595378144701410534538583297058585837127332630261862085155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH3)) = q11EdgeS003G003082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 2 3 q11EdgeS003G003082F00LogH3 q11EdgeS003G003082F00LogH2 q11EdgeS003G003082F00LogH3_exact hBridge32
theorem q11EdgeS003G003082F00LogH1_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 1 5 = q11EdgeS003G003082F00LogH1 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH1 = N3.frac (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397) (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH2 = N3.frac (1406998788013779025734302385250890552620372330712766951899225540282656) (7032544340010595378144701410534538583297058585837127332630261862085155) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7032544340010595378144701410534538583297058585837127332630261862085155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (1406998788013779025734302385250890552620372330712766951899225540282656 : Int) * (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) = (10837811761303193966212061384162479937731186888462923715504293964522982134872305571748000 : Int) * 79008140017271009177361 * 7032544340010595378144701410534538583297058585837127332630261862085155 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH2) = N3.frac (10837811761303193966212061384162479937731186888462923715504293964522982134872305571748000) (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 + (10837811761303193966212061384162479937731186888462923715504293964522982134872305571748000 : Int) * 3) * (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) = (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397 : Int) * 3 * 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH2)) = N3.frac (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397) (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397 : Int) * 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 = (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397 : Int) * 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH2)) = q11EdgeS003G003082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 1 4 q11EdgeS003G003082F00LogH2 q11EdgeS003G003082F00LogH1 q11EdgeS003G003082F00LogH2_exact hBridge32
theorem q11EdgeS003G003082F00LogH0_exact : hsum (q11EdgeS003G003082F00LogY ^ 2) 0 6 = q11EdgeS003G003082F00LogH0 := by
  have hBridge1 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt2 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge6 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge8 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082F00LogH0 = N3.frac (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076) (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082F00LogH1 = N3.frac (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397) (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191) := rfl
  have hInt19 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38513934246534180625 : Int) * (37052721004642893791054922652159165643358582113209050902112051225627630001919228631750426397 : Int) * (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) = (1427046060427992317844061722906988373506191758810772928988358354994553281318471808737970434886547029278765958125 : Int) * 79008140017271009177361 * 111125649578644771791266131772325009490262552778961763935189640794989321059353068978536035191 := rfl
  have hBridge23 : ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH1) = N3.frac (1427046060427992317844061722906988373506191758810772928988358354994553281318471808737970434886547029278765958125) (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 + (1427046060427992317844061722906988373506191758810772928988358354994553281318471808737970434886547029278765958125 : Int) * 1) * (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) = (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076 : Int) * 1 * 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH1)) = N3.frac (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076) (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076 : Int) * 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 = (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076 : Int) * 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082F00LogY ^ 2) * q11EdgeS003G003082F00LogH1)) = q11EdgeS003G003082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 0 5 q11EdgeS003G003082F00LogH1 q11EdgeS003G003082F00LogH0 q11EdgeS003G003082F00LogH1_exact hBridge32
theorem q11EdgeS003G003082F00LogP0_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F00LogP0 := by
  have hBridge1 : q11EdgeS003G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082F00LogP1_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F00LogP1 := by
  have hBridge1 : q11EdgeS003G003082F00LogP1 = N3.frac (38513934246534180625) (79008140017271009177361) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38513934246534180625 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 1 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP0 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38513934246534180625 : Int) * 79008140017271009177361 = (38513934246534180625 : Int) * 79008140017271009177361 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP0 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 0 q11EdgeS003G003082F00LogP0 q11EdgeS003G003082F00LogP1 q11EdgeS003G003082F00LogP0_exact hBridge19
theorem q11EdgeS003G003082F00LogP2_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F00LogP2 := by
  have hBridge1 : q11EdgeS003G003082F00LogP2 = N3.frac (1483323131146358383449759716440125390625) (6242286188988700622350733195084487885954924321) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP1 = N3.frac (38513934246534180625) (79008140017271009177361) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6242286188988700622350733195084487885954924321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38513934246534180625 : Int) * (38513934246534180625 : Int) * (6242286188988700622350733195084487885954924321 : Int) = (1483323131146358383449759716440125390625 : Int) * 79008140017271009177361 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP1 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (1483323131146358383449759716440125390625) (6242286188988700622350733195084487885954924321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6242286188988700622350733195084487885954924321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6242286188988700622350733195084487885954924321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1483323131146358383449759716440125390625 : Int) * 6242286188988700622350733195084487885954924321 = (1483323131146358383449759716440125390625 : Int) * 6242286188988700622350733195084487885954924321 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP1 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 1 q11EdgeS003G003082F00LogP1 q11EdgeS003G003082F00LogP2 q11EdgeS003G003082F00LogP1_exact hBridge19
theorem q11EdgeS003G003082F00LogP3_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F00LogP3 := by
  have hBridge1 : q11EdgeS003G003082F00LogP3 = N3.frac (57128609539334043859807619051219776791954123799992431640625) (493191421247496299246511527492032575971482030695071267483161221496881) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP2 = N3.frac (1483323131146358383449759716440125390625) (6242286188988700622350733195084487885954924321) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (6242286188988700622350733195084487885954924321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (493191421247496299246511527492032575971482030695071267483161221496881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1483323131146358383449759716440125390625 : Int) * (38513934246534180625 : Int) * (493191421247496299246511527492032575971482030695071267483161221496881 : Int) = (57128609539334043859807619051219776791954123799992431640625 : Int) * 6242286188988700622350733195084487885954924321 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP2 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (57128609539334043859807619051219776791954123799992431640625) (493191421247496299246511527492032575971482030695071267483161221496881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (493191421247496299246511527492032575971482030695071267483161221496881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (493191421247496299246511527492032575971482030695071267483161221496881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57128609539334043859807619051219776791954123799992431640625 : Int) * 493191421247496299246511527492032575971482030695071267483161221496881 = (57128609539334043859807619051219776791954123799992431640625 : Int) * 493191421247496299246511527492032575971482030695071267483161221496881 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP2 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 2 q11EdgeS003G003082F00LogP2 q11EdgeS003G003082F00LogP3 q11EdgeS003G003082F00LogP2_exact hBridge19
theorem q11EdgeS003G003082F00LogP4_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F00LogP4 := by
  have hBridge1 : q11EdgeS003G003082F00LogP4 = N3.frac (2200247511393836712195013103981304835784660433260538716327488484472808837890625) (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP3 = N3.frac (57128609539334043859807619051219776791954123799992431640625) (493191421247496299246511527492032575971482030695071267483161221496881) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (493191421247496299246511527492032575971482030695071267483161221496881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57128609539334043859807619051219776791954123799992431640625 : Int) * (38513934246534180625 : Int) * (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 : Int) = (2200247511393836712195013103981304835784660433260538716327488484472808837890625 : Int) * 493191421247496299246511527492032575971482030695071267483161221496881 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP3 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (2200247511393836712195013103981304835784660433260538716327488484472808837890625) (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2200247511393836712195013103981304835784660433260538716327488484472808837890625 : Int) * 38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 = (2200247511393836712195013103981304835784660433260538716327488484472808837890625 : Int) * 38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP3 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 3 q11EdgeS003G003082F00LogP3 q11EdgeS003G003082F00LogP4 q11EdgeS003G003082F00LogP3_exact hBridge19
theorem q11EdgeS003G003082F00LogP5_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F00LogP5 := by
  have hBridge1 : q11EdgeS003G003082F00LogP5 = N3.frac (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625) (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP4 = N3.frac (2200247511393836712195013103981304835784660433260538716327488484472808837890625) (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2200247511393836712195013103981304835784660433260538716327488484472808837890625 : Int) * (38513934246534180625 : Int) * (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 : Int) = (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625 : Int) * 38966136865239075822911500751334743587494661364051527613637925993048203488344582628837311041 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP4 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625) (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625 : Int) * 3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 = (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625 : Int) * 3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP4 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 4 q11EdgeS003G003082F00LogP4 q11EdgeS003G003082F00LogP5 q11EdgeS003G003082F00LogP4_exact hBridge19
theorem q11EdgeS003G003082F00LogP6_exact : (q11EdgeS003G003082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F00LogP6 := by
  have hBridge1 : q11EdgeS003G003082F00LogP6 = N3.frac (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625) (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161) := rfl
  have hBridge2 : q11EdgeS003G003082F00LogP5 = N3.frac (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625) (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801) := rfl
  have hBridge3 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hInt4 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge8 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge10 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge9.trans hBridge8
  have hInt11 : (3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84740187979922692533930615331912612480460163147529231782826023452632467060763192410373687744140625 : Int) * (38513934246534180625 : Int) * (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 : Int) = (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625 : Int) * 3078641997380954543493055925216415270932096257573368102204298010236823619605322804514799408531050118158124692542801 * 79008140017271009177361 := rfl
  have hBridge15 : (q11EdgeS003G003082F00LogP5 * (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625) (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625 : Int) * 243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 = (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625 : Int) * 243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 := rfl
  have hBridge19 : (q11EdgeS003G003082F00LogP5 * (q11EdgeS003G003082F00LogY ^ 2)) = q11EdgeS003G003082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00LogY ^ 2) 5 q11EdgeS003G003082F00LogP5 q11EdgeS003G003082F00LogP6 q11EdgeS003G003082F00LogP5_exact hBridge19
def q11EdgeS003G003082F00LogPositive : QI := ⟨((1167464783705 : Rat) / 549755813888), ((583732391853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G003082F00LogPositive_exact : logPos q11EdgeS003G003082F00LogArgument q11EdgeS003G003082F00LogK = q11EdgeS003G003082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082F00LogArgument q11EdgeS003G003082F00LogK q11EdgeS003G003082F00LogDown q11EdgeS003G003082F00LogUp q11EdgeS003G003082F00LogY q11EdgeS003G003082F00LogH0 q11EdgeS003G003082F00LogP6 q11EdgeS003G003082F00LogPositive
    q11EdgeS003G003082F00LogDown_exact q11EdgeS003G003082F00LogUp_exact q11EdgeS003G003082F00LogY_exact q11EdgeS003G003082F00LogH0_exact q11EdgeS003G003082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00LogDown = N3.frac (143644913047) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G003082F00LogUp = N3.frac (1149159304377) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F00LogY = N3.frac (6205959575) (281083866519) := rfl
  have hBridge7 : q11EdgeS003G003082F00LogH0 = N3.frac (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076) (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951) := rfl
  have hBridge8 : q11EdgeS003G003082F00LogP6 = N3.frac (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625) (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (143644913047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143644913046 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (281083866519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281083866518 rfl
  have hInt15 : (0 : Int) * 281083866519 ≤ (6205959575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6205959575 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6205959575 : Int) * (8781257927480187245983225774377128316587262185579156842178282683845195246229831655054647394764177624739486222469076 : Int) * (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) = (54496131715590323662002480283882529137328351083630395325143077278865787256084506410324486147785552997252771402912542343602700 : Int) * 281083866519 * 8779830881419759253665381712654221328213755993820346069249294325490200692948513183245909424329291077710207456510951 := rfl
  have hBridge21 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0) = N3.frac (54496131715590323662002480283882529137328351083630395325143077278865787256084506410324486147785552997252771402912542343602700) (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (54496131715590323662002480283882529137328351083630395325143077278865787256084506410324486147785552997252771402912542343602700 : Int) * (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) = (108992263431180647324004960567765058274656702167260790650286154557731574512169012820648972295571105994505542805825084687205400 : Int) * 1 * 2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) = N3.frac (108992263431180647324004960567765058274656702167260790650286154557731574512169012820648972295571105994505542805825084687205400) (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (68370215121516716053140619307826194317933606474186040361561689096599931942655399149406094893000731032161468295260629077596449981332220686782876341559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6205959575 : Int) * (3263678027897688714992811434169059712295157345066568240484403951551860601457186348219988853165136776030063629150390625 : Int) * (68370215121516716053140619307826194317933606474186040361561689096599931942655399149406094893000731032161468295260629077596449981332220686782876341559 : Int) = (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 281083866519 * 243237777992125344096510917214071007134328918656147029011694968787465884441622861143527284342638401231937439112514192394812102550292728161 := rfl
  have hBridge31 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) = N3.frac (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375) (68370215121516716053140619307826194317933606474186040361561689096599931942655399149406094893000731032161468295260629077596449981332220686782876341559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (281083866519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (6205959575 : Int) * (6205959575 : Int) * (79008140017271009177361 : Int) = (38513934246534180625 : Int) * 281083866519 * 281083866519 := rfl
  have hBridge36 : (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) = N3.frac (38513934246534180625) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082F00LogY ^ 2) = (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogY) := pow_two q11EdgeS003G003082F00LogY
  have hBridge38 : (q11EdgeS003G003082F00LogY ^ 2) = N3.frac (38513934246534180625) (79008140017271009177361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79008140017271009177361 - (38513934246534180625 : Int) * 1) * (79008140017271009177361 : Int) = (78969626083024474996736 : Int) * 1 * 79008140017271009177361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2)) = N3.frac (78969626083024474996736) (79008140017271009177361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (68370215121516716053140619307826194317933606474186040361561689096599931942655399149406094893000731032161468295260629077596449981332220686782876341559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79008140017271009177361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68336886834468876696402990103743160474867961745858677343728831400962268770137550135684454377525083522721011652968370723774251153200119279669093597184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (78969626083024474996736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 79008140017271009177361 * (68336886834468876696402990103743160474867961745858677343728831400962268770137550135684454377525083522721011652968370723774251153200119279669093597184 : Int) = (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 68370215121516716053140619307826194317933606474186040361561689096599931942655399149406094893000731032161468295260629077596449981332220686782876341559 * (78969626083024474996736 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))) = N3.frac (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375) (68336886834468876696402990103743160474867961745858677343728831400962268770137550135684454377525083522721011652968370723774251153200119279669093597184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (68336886834468876696402990103743160474867961745858677343728831400962268770137550135684454377525083522721011652968370723774251153200119279669093597184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * (34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 : Int) = (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 1 * 68336886834468876696402990103743160474867961745858677343728831400962268770137550135684454377525083522721011652968370723774251153200119279669093597184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2)))) = N3.frac (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375) (34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G003082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G003082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G003082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1149159304377 : Int) * 137438953472 - (143644913047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1149159304376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (143644913047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1149159304376 : Int) = (1 : Int) * 1099511627776 * (143644913047 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) / q11EdgeS003G003082F00LogDown) = N3.frac (1) (1149159304376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((108992263431180647324004960567765058274656702167260790650286154557731574512169012820648972295571105994505542805825084687205400 : Int) * 34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 - (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569) * (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) = (116195556902888311752313387190960484280179508560372736578440512178484121809397206512720846356499075349602454188474896489184192949774131504876389457525 : Int) * 2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 * 34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) = N3.frac (116195556902888311752313387190960484280179508560372736578440512178484121809397206512720846356499075349602454188474896489184192949774131504876389457525) (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((116195556902888311752313387190960484280179508560372736578440512178484121809397206512720846356499075349602454188474896489184192949774131504876389457525 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) * (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Int) = (2664157947273551653317874443520740233639214801466774683698781363754003460086736786039364856971300794421584684241123019865278928384605608100104579661706763565351169017 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogK : Rat) * L2.lo)) = N3.frac (2664157947273551653317874443520740233639214801466774683698781363754003460086736786039364856971300794421584684241123019865278928384605608100104579661706763565351169017) (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((108992263431180647324004960567765058274656702167260790650286154557731574512169012820648972295571105994505542805825084687205400 : Int) * 34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 + (20254253906948778401179084176050958290264876951747448184425089341301105408678484570295124029693449631388403867185115814208984375 : Int) * 2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569) * (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) = (116195556902888311755432542292630596153961087523484584155141303229053228829798670271281216589435561973427903289047687732418007145320639340264573051275 : Int) * 2467868811532385727266395214810882761021518278466634343395254976721031710819261184139004991780938584388993608869722648345749569 * 34168443417234438348201495051871580237433980872929338671864415700481134385068775067842227188762541761360505826484185361887125576600059639834546798592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) = N3.frac (116195556902888311755432542292630596153961087523484584155141303229053228829798670271281216589435561973427903289047687732418007145320639340264573051275) (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1149159304376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((116195556902888311755432542292630596153961087523484584155141303229053228829798670271281216589435561973427903289047687732418007145320639340264573051275 : Int) * 1149159304376 + (1 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) * (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) = (116195556905177785576084138910819326226284592960715746739729872983981008434743853934164310318431562210686757372532904689986877593955507966548169662859 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 * 1149159304376 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) / q11EdgeS003G003082F00LogDown)) = N3.frac (116195556905177785576084138910819326226284592960715746739729872983981008434743853934164310318431562210686757372532904689986877593955507966548169662859) (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((116195556905177785576084138910819326226284592960715746739729872983981008434743853934164310318431562210686757372532904689986877593955507966548169662859 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584) * (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Int) = (2664157947274643359513545363963912687140219797650802043277932808373727525799926544077053401247005833399091253943587197639554212908616849669751274900549066734983975943 : Int) * 2630970143127051752811515118994111678282416527215559077733560008937047347650295680223851493534715715624758948639282272865308669398204592267260103491584 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) / q11EdgeS003G003082F00LogDown)) + ((q11EdgeS003G003082F00LogK : Rat) * L2.hi)) = N3.frac (2664157947274643359513545363963912687140219797650802043277932808373727525799926544077053401247005833399091253943587197639554212908616849669751274900549066734983975943) (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2334929567410 : Int) * 1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 ≤ (2664157947273551653317874443520740233639214801466774683698781363754003460086736786039364856971300794421584684241123019865278928384605608100104579661706763565351169017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739763759437594483422689918787927151867224737945515336104270952016036193818111933228004745589385207990744318581812500843006513300991528772652302128033198946167816192 rfl
  have hInt114 : (2664157947273551653317874443520740233639214801466774683698781363754003460086736786039364856971300794421584684241123019865278928384605608100104579661706763565351169017 : Int) * 1099511627776 < ((2334929567410 : Int)+1) * 1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 514780566928377917629553847517095888085252014915297364993961321532589441162230779281079714447233842809941062658689986752222001083375742778127089871966801053832183807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogK : Rat) * L2.lo))) = N3.frac (2334929567410) 1099511627776 := root129_rdn_cert (2334929567410 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2334929567412 : Int)-1) * 1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 < (2664157947274643359513545363963912687140219797650802043277932808373727525799926544077053401247005833399091253943587197639554212908616849669751274900549066734983975943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685563089326900183271185806856577518123338567276773821660763486737471772028280093807214621756541260480451040264168798968919574081619412500362769939884994364354592767 rfl
  have hInt118 : (2664157947274643359513545363963912687140219797650802043277932808373727525799926544077053401247005833399091253943587197639554212908616849669751274900549066734983975943 : Int) * 1099511627776 ≤ (2334929567412 : Int) * 1254544326365972401052243766305023039952476752860812701098232273548625634980342712509084460036619050800685381240502487595228514384367271550779392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568981237039072217781057959448445521829138185584038879437468786811153862952062618701869838280077790320234340976333688626308940302747859050416622060115005635645407232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) / q11EdgeS003G003082F00LogDown)) + ((q11EdgeS003G003082F00LogK : Rat) * L2.hi))) = N3.frac (2334929567412) 1099511627776 := root129_rup_cert (2334929567412 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082F00LogPositive.lo = N3.frac (1167464783705) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G003082F00LogPositive.hi = N3.frac (583732391853) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2334929567410 : Int) * 549755813888 = (1167464783705 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogK : Rat) * L2.lo))) = q11EdgeS003G003082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2334929567412 : Int) * 274877906944 = (583732391853 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082F00LogY * q11EdgeS003G003082F00LogP6) / ((1 : Rat) - (q11EdgeS003G003082F00LogY ^ 2))))) + ((q11EdgeS003G003082F00LogUp - q11EdgeS003G003082F00LogDown) / q11EdgeS003G003082F00LogDown)) + ((q11EdgeS003G003082F00LogK : Rat) * L2.hi))) = q11EdgeS003G003082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082F00LogValue : QI := ⟨((1167464783705 : Rat) / 549755813888), ((583732391853 : Rat) / 274877906944)⟩
theorem q11EdgeS003G003082F00LogValue_exact : logI q11EdgeS003G003082F00LogArgument = q11EdgeS003G003082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082F00LogArgument q11EdgeS003G003082F00LogK q11EdgeS003G003082F00LogPositive q11EdgeS003G003082F00LogValue q11EdgeS003G003082F00LogK_exact q11EdgeS003G003082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00LogArgument = N3.frac (831334002021005534280187614504058832705961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (831334002021005534280187614504058832705961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831334002021005534280187614504058832705960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F00LogPositive.lo = N3.frac (1167464783705) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G003082F00LogPositive.hi = N3.frac (583732391853) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G003082F00LogValue.lo = N3.frac (1167464783705) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G003082F00LogValue.hi = N3.frac (583732391853) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1167464783705 : Int) * 549755813888 = (1167464783705 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G003082F00LogPositive.lo = q11EdgeS003G003082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (583732391853 : Int) * 274877906944 = (583732391853 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G003082F00LogPositive.hi = q11EdgeS003G003082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082F00AtanMagnitude : Rat := ((303078901304607115823 : Rat) / 22663279837500000000)
def q11EdgeS003G003082F00AtanReduced : Rat := ((22663279837500000000 : Rat) / 303078901304607115823)
def q11EdgeS003G003082F00AtanRatio : Rat := ((22663279837500000000 : Rat) / 303078901304607115823)
def q11EdgeS003G003082F00AtanDown : Rat := ((20554498843 : Rat) / 274877906944)
def q11EdgeS003G003082F00AtanUp : Rat := ((82217995373 : Rat) / 1099511627776)
def q11EdgeS003G003082F00AtanIndex : Nat := 0
theorem q11EdgeS003G003082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082F00AtanArgument = q11EdgeS003G003082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082F00AtanArgument = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (0 : Int) * 22663279837500000000 ≤ (303078901304607115823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303078901304607115823 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082F00AtanMagnitude = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (303078901304607115823 : Int) * 22663279837500000000 = (303078901304607115823 : Int) * 22663279837500000000 := rfl
  have hBridge11 : q11EdgeS003G003082F00AtanArgument = q11EdgeS003G003082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082F00AtanMagnitude = q11EdgeS003G003082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G003082F00AtanMagnitude = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt5 : (1 : Int) * 22663279837500000000 < (303078901304607115823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280415621467107115822 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (22663279837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 22663279837500000000 * (303078901304607115823 : Int) = (22663279837500000000 : Int) * 1 * (303078901304607115823 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082F00AtanMagnitude) = N3.frac (22663279837500000000) (303078901304607115823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082F00AtanReduced = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hInt14 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (22663279837500000000 : Int) * 303078901304607115823 = (22663279837500000000 : Int) * 303078901304607115823 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082F00AtanMagnitude) = q11EdgeS003G003082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082F00AtanIndex_exact : atIdx q11EdgeS003G003082F00AtanReduced = q11EdgeS003G003082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G003082F00AtanReduced = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (303078901304607115823 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303078901304607115822 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (22663279837500000000 : Int) * 8 < (1 : Int) * 303078901304607115823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121772662604607115822 rfl
  have hBridge13 : q11EdgeS003G003082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082F00AtanIndex]
theorem q11EdgeS003G003082F00AtanRatio_exact : (q11EdgeS003G003082F00AtanReduced - (q11EdgeS003G003082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082F00AtanReduced * ((q11EdgeS003G003082F00AtanIndex : Rat) / 4)) = q11EdgeS003G003082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G003082F00AtanReduced = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((22663279837500000000 : Int) * 1 - (0 : Int) * 303078901304607115823) * (303078901304607115823 : Int) = (22663279837500000000 : Int) * 303078901304607115823 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082F00AtanReduced - ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (22663279837500000000) (303078901304607115823) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22663279837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 303078901304607115823 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082F00AtanReduced * ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082F00AtanReduced * ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (22663279837500000000 : Int) * 1 * (303078901304607115823 : Int) = (22663279837500000000 : Int) * 303078901304607115823 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F00AtanReduced - ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F00AtanReduced * ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (22663279837500000000) (303078901304607115823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082F00AtanRatio = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hInt35 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (303078901304607115823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (22663279837500000000 : Int) * 303078901304607115823 = (22663279837500000000 : Int) * 303078901304607115823 := rfl
  have hBridge38 : ((q11EdgeS003G003082F00AtanReduced - ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082F00AtanReduced * ((q11EdgeS003G003082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082F00AtanDown_exact : rdn q11EdgeS003G003082F00AtanRatio = q11EdgeS003G003082F00AtanDown := by
  have hBridge1 : q11EdgeS003G003082F00AtanRatio = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hInt2 : 0 < (303078901304607115823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82217995372 : Int) * 303078901304607115823 ≤ (22663279837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59593155386318028844 rfl
  have hInt4 : (22663279837500000000 : Int) * 1099511627776 < ((82217995372 : Int)+1) * 303078901304607115823 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243485745918289086978 rfl
  have hBridge5 : (rdn q11EdgeS003G003082F00AtanRatio) = N3.frac (82217995372) 1099511627776 := root129_rdn_cert (82217995372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82217995372 : Int) * 274877906944 = (20554498843 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082F00AtanRatio) = q11EdgeS003G003082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082F00AtanUp_exact : rup q11EdgeS003G003082F00AtanRatio = q11EdgeS003G003082F00AtanUp := by
  have hBridge1 : q11EdgeS003G003082F00AtanRatio = N3.frac (22663279837500000000) (303078901304607115823) := rfl
  have hInt2 : 0 < (303078901304607115823 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82217995373 : Int)-1) * 303078901304607115823 < (22663279837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59593155386318028843 rfl
  have hInt4 : (22663279837500000000 : Int) * 1099511627776 ≤ (82217995373 : Int) * 303078901304607115823 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243485745918289086979 rfl
  have hBridge5 : (rup q11EdgeS003G003082F00AtanRatio) = N3.frac (82217995373) 1099511627776 := root129_rup_cert (82217995373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082F00AtanUp = N3.frac (82217995373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82217995373 : Int) * 1099511627776 = (82217995373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082F00AtanRatio) = q11EdgeS003G003082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082F00AtanH0 : Rat := ((8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G003082F00AtanH1 : Rat := ((37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G003082F00AtanH2 : Rat := ((297743128774011993189213085576702426790494301692146741423517612048177453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G003082F00AtanH3 : Rat := ((562743318508351587505790567324424146530123791439 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G003082F00AtanH4 : Rat := ((827334114180875562562655 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G003082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082F00AtanP1 : Rat := ((422487422686888338649 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G003082F00AtanP2 : Rat := ((178495622328609451267173535527983307145201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G003082F00AtanP3 : Rat := ((75412155438506405388120674975111433943606181056193805903173449 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G003082F00AtanP4 : Rat := ((31860687190477580906009828274125856363540271102864314250016591535053657340497330401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G003082F00AtanP5 : Rat := ((13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G003082F00AtanP6 : Rat := ((5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G003082F00AtanH6_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 6 0 = q11EdgeS003G003082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082F00AtanH5_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 5 1 = q11EdgeS003G003082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-422487422686888338649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH6)) = q11EdgeS003G003082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 5 0 q11EdgeS003G003082F00AtanH6 q11EdgeS003G003082F00AtanH5 q11EdgeS003G003082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e495ec3ba9d6293 : q11EdgeS003G003082F00AtanH4 = N3.frac (827334114180875562562655) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanH4_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 4 2 = q11EdgeS003G003082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH4 = N3.frac (827334114180875562562655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7e495ec3ba9d6293
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-422487422686888338649 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-422487422686888338649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH5) = N3.frac (-422487422686888338649) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-422487422686888338649 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827334114180875562562655 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH5)) = N3.frac (827334114180875562562655) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827334114180875562562655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827334114180875562562655 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH5)) = q11EdgeS003G003082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 4 1 q11EdgeS003G003082F00AtanH5 q11EdgeS003G003082F00AtanH4 q11EdgeS003G003082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1d5d7c70641d203 : q11EdgeS003G003082F00AtanH3 = N3.frac (562743318508351587505790567324424146530123791439) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanH3_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 3 3 = q11EdgeS003G003082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH3 = N3.frac (562743318508351587505790567324424146530123791439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d1d5d7c70641d203
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH4 = N3.frac (827334114180875562562655) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7e495ec3ba9d6293
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-422487422686888338649 : Int) * (827334114180875562562655 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-349538257601217913327239511082275353920553095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH4) = N3.frac (-349538257601217913327239511082275353920553095) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-349538257601217913327239511082275353920553095 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562743318508351587505790567324424146530123791439 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH4)) = N3.frac (562743318508351587505790567324424146530123791439) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562743318508351587505790567324424146530123791439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562743318508351587505790567324424146530123791439 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH4)) = q11EdgeS003G003082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 3 2 q11EdgeS003G003082F00AtanH4 q11EdgeS003G003082F00AtanH3 q11EdgeS003G003082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0435f571e15f7c04 : q11EdgeS003G003082F00AtanH2 = N3.frac (297743128774011993189213085576702426790494301692146741423517612048177453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanH2_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 2 4 = q11EdgeS003G003082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH2 = N3.frac (297743128774011993189213085576702426790494301692146741423517612048177453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0435f571e15f7c04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH3 = N3.frac (562743318508351587505790567324424146530123791439) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d1d5d7c70641d203
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-422487422686888338649 : Int) * (562743318508351587505790567324424146530123791439 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-237751974270860170810955541634247623758871132996625249391843679025911 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH3) = N3.frac (-237751974270860170810955541634247623758871132996625249391843679025911) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-237751974270860170810955541634247623758871132996625249391843679025911 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297743128774011993189213085576702426790494301692146741423517612048177453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH3)) = N3.frac (297743128774011993189213085576702426790494301692146741423517612048177453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297743128774011993189213085576702426790494301692146741423517612048177453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297743128774011993189213085576702426790494301692146741423517612048177453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH3)) = q11EdgeS003G003082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 2 3 q11EdgeS003G003082F00AtanH3 q11EdgeS003G003082F00AtanH2 q11EdgeS003G003082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e91cb5dcd139ab5c : q11EdgeS003G003082F00AtanH1 = N3.frac (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanH1_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 1 5 = q11EdgeS003G003082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH1 = N3.frac (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e91cb5dcd139ab5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH2 = N3.frac (297743128774011993189213085576702426790494301692146741423517612048177453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0435f571e15f7c04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-422487422686888338649 : Int) * (297743128774011993189213085576702426790494301692146741423517612048177453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-125792727098462630667328560902106071015291865625574494504542630752549633753860482839510280997 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH2) = N3.frac (-125792727098462630667328560902106071015291865625574494504542630752549633753860482839510280997) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-125792727098462630667328560902106071015291865625574494504542630752549633753860482839510280997 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH2)) = N3.frac (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH2)) = q11EdgeS003G003082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 1 4 q11EdgeS003G003082F00AtanH2 q11EdgeS003G003082F00AtanH1 q11EdgeS003G003082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22b8ecbe877c36dd : q11EdgeS003G003082F00AtanH0 = N3.frac (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanH0_exact : hsum (-q11EdgeS003G003082F00AtanDown ^ 2) 0 6 = q11EdgeS003G003082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge8 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (-422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082F00AtanH0 = N3.frac (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22b8ecbe877c36dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082F00AtanH1 = N3.frac (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e91cb5dcd139ab5c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-422487422686888338649 : Int) * (37518632115562840243573547760903202345215844049320927417251332873316416785872601847429673227483 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-15851150185241661335747215773365899070704250520560831167513958601974987977574034683898687824929728632916751717890467 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH1) = N3.frac (-15851150185241661335747215773365899070704250520560831167513958601974987977574034683898687824929728632916751717890467) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-15851150185241661335747215773365899070704250520560831167513958601974987977574034683898687824929728632916751717890467 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH1)) = N3.frac (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082F00AtanDown ^ 2)) * q11EdgeS003G003082F00AtanH1)) = q11EdgeS003G003082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082F00AtanDown ^ 2) 0 5 q11EdgeS003G003082F00AtanH1 q11EdgeS003G003082F00AtanH0 q11EdgeS003G003082F00AtanH1_exact hBridge33
theorem q11EdgeS003G003082F00AtanP0_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26b5418f04f55fe3 : q11EdgeS003G003082F00AtanP1 = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP1_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP1 = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26b5418f04f55fe3
  have hBridge2 : q11EdgeS003G003082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP0 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422487422686888338649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (422487422686888338649 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP0 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 0 q11EdgeS003G003082F00AtanP0 q11EdgeS003G003082F00AtanP1 q11EdgeS003G003082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5928a62735559bc6 : q11EdgeS003G003082F00AtanP2 = N3.frac (178495622328609451267173535527983307145201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP2_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP2 = N3.frac (178495622328609451267173535527983307145201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5928a62735559bc6
  have hBridge2 : q11EdgeS003G003082F00AtanP1 = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_26b5418f04f55fe3
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (422487422686888338649 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (178495622328609451267173535527983307145201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP1 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (178495622328609451267173535527983307145201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178495622328609451267173535527983307145201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (178495622328609451267173535527983307145201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP1 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 1 q11EdgeS003G003082F00AtanP1 q11EdgeS003G003082F00AtanP2 q11EdgeS003G003082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_553e750aed809fc6 : q11EdgeS003G003082F00AtanP3 = N3.frac (75412155438506405388120674975111433943606181056193805903173449) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP3_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP3 = N3.frac (75412155438506405388120674975111433943606181056193805903173449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_553e750aed809fc6
  have hBridge2 : q11EdgeS003G003082F00AtanP2 = N3.frac (178495622328609451267173535527983307145201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5928a62735559bc6
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178495622328609451267173535527983307145201 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (75412155438506405388120674975111433943606181056193805903173449 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP2 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (75412155438506405388120674975111433943606181056193805903173449) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75412155438506405388120674975111433943606181056193805903173449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (75412155438506405388120674975111433943606181056193805903173449 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP2 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 2 q11EdgeS003G003082F00AtanP2 q11EdgeS003G003082F00AtanP3 q11EdgeS003G003082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a50a4d5754e1f008 : q11EdgeS003G003082F00AtanP4 = N3.frac (31860687190477580906009828274125856363540271102864314250016591535053657340497330401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP4_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP4 = N3.frac (31860687190477580906009828274125856363540271102864314250016591535053657340497330401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a50a4d5754e1f008
  have hBridge2 : q11EdgeS003G003082F00AtanP3 = N3.frac (75412155438506405388120674975111433943606181056193805903173449) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_553e750aed809fc6
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75412155438506405388120674975111433943606181056193805903173449 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (31860687190477580906009828274125856363540271102864314250016591535053657340497330401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP3 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (31860687190477580906009828274125856363540271102864314250016591535053657340497330401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31860687190477580906009828274125856363540271102864314250016591535053657340497330401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (31860687190477580906009828274125856363540271102864314250016591535053657340497330401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP3 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 3 q11EdgeS003G003082F00AtanP3 q11EdgeS003G003082F00AtanP4 q11EdgeS003G003082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_31f2a844979415d3 : q11EdgeS003G003082F00AtanP5 = N3.frac (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP5_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP5 = N3.frac (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31f2a844979415d3
  have hBridge2 : q11EdgeS003G003082F00AtanP4 = N3.frac (31860687190477580906009828274125856363540271102864314250016591535053657340497330401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a50a4d5754e1f008
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31860687190477580906009828274125856363540271102864314250016591535053657340497330401 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP4 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP4 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 4 q11EdgeS003G003082F00AtanP4 q11EdgeS003G003082F00AtanP5 q11EdgeS003G003082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7a584090d0346ca : q11EdgeS003G003082F00AtanP6 = N3.frac (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanP6_exact : (q11EdgeS003G003082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G003082F00AtanP6 = N3.frac (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e7a584090d0346ca
  have hBridge2 : q11EdgeS003G003082F00AtanP5 = N3.frac (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_31f2a844979415d3
  have hBridge3 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20554498843 : Int) * (20554498843 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (422487422686888338649 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082F00AtanDown ^ 2) = (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanDown) := pow_two q11EdgeS003G003082F00AtanDown
  have hBridge10 : (q11EdgeS003G003082F00AtanDown ^ 2) = N3.frac (422487422686888338649) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13460739616138030598259137615607717521454520361716822337140905015334395301656736656686251208562530968249 : Int) * (422487422686888338649 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082F00AtanP5 * (q11EdgeS003G003082F00AtanDown ^ 2)) = N3.frac (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082F00AtanP5 * (q11EdgeS003G003082F00AtanDown ^ 2)) = q11EdgeS003G003082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082F00AtanDown ^ 2) 5 q11EdgeS003G003082F00AtanP5 q11EdgeS003G003082F00AtanP6 q11EdgeS003G003082F00AtanP5_exact hBridge19
def q11EdgeS003G003082F00AtanSeries : QI := ⟨((171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Rat) / (45045 * 2 ^ 494)), ((171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G003082F00AtanShifted : QI := ⟨((171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Rat) / (45045 * 2 ^ 494)), ((171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G003082F00AtanPositive : QI := ⟨((65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G003082F00AtanValue : QI := ⟨((1645043561411 : Rat) / 1099511627776), ((1645043561413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a36e934e97b6bfef : q11EdgeS003G003082F00AtanSeries.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4762594ac813091c : q11EdgeS003G003082F00AtanSeries.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanSeries_exact : atser q11EdgeS003G003082F00AtanRatio = q11EdgeS003G003082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082F00AtanRatio q11EdgeS003G003082F00AtanDown q11EdgeS003G003082F00AtanUp q11EdgeS003G003082F00AtanH0 q11EdgeS003G003082F00AtanP6 q11EdgeS003G003082F00AtanSeries
    q11EdgeS003G003082F00AtanDown_exact q11EdgeS003G003082F00AtanUp_exact q11EdgeS003G003082F00AtanH0_exact q11EdgeS003G003082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00AtanDown = N3.frac (20554498843) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G003082F00AtanUp = N3.frac (82217995373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G003082F00AtanH0 = N3.frac (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_22b8ecbe877c36dd
  have hBridge7 : q11EdgeS003G003082F00AtanP6 = N3.frac (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e7a584090d0346ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20554498843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20554498843 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20554498843 : Int) * (8517145816721437743073432405913985465591876785239612462860038331754989133162290638350503347998584814829268622432929373 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (175065663835463082143299397651397720610027047692406173845625038360993574297061875857205152494904537942045571142333850642429215439 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) = N3.frac (175065663835463082143299397651397720610027047692406173845625038360993574297061875857205152494904537942045571142333850642429215439) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20554498843 : Int) * (5686993187881451215531450566266278127311798258683031268521486447229708753529221656958300375340085804860069164289168978555601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) = N3.frac (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat)) = N3.frac (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((175065663835463082143299397651397720610027047692406173845625038360993574297061875857205152494904537942045571142333850642429215439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) - ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat))) = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((175065663835463082143299397651397720610027047692406173845625038360993574297061875857205152494904537942045571142333850642429215439 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (116893294900458170630802144294431908597746564008349780912557715500223229129643358714639927964174259407517015414281700687152592565669643 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171958638425166816284649093069543968435440416479481247619047721971067207500699091246309800751955156295661407794606358214365825261619367832677817755442147 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) + ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat))) = N3.frac (171958638425166816284649093069543968435440416479481247619047721971067207500699091246309800751955156295661407794606358214365825261619367832677817755442147) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82217995373 : Int) * 274877906944 - (20554498843 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G003082F00AtanUp - q11EdgeS003G003082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((171958638425166816284649093069543968435440416479481247619047721971067207500699091246309800751955156295661407794606358214365825261619367832677817755442147 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) + ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F00AtanUp - q11EdgeS003G003082F00AtanDown)) = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082F00AtanSeries.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a36e934e97b6bfef
  have hBridge52 : q11EdgeS003G003082F00AtanSeries.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4762594ac813091c
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) - ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat))) = q11EdgeS003G003082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanH0) + ((q11EdgeS003G003082F00AtanDown * q11EdgeS003G003082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G003082F00AtanUp - q11EdgeS003G003082F00AtanDown)) = q11EdgeS003G003082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77a8f6d87426c51d : q11EdgeS003G003082F00AtanShifted.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b7c955666b21ba8 : q11EdgeS003G003082F00AtanShifted.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanShifted_exact : atanS q11EdgeS003G003082F00AtanReduced = q11EdgeS003G003082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082F00AtanReduced q11EdgeS003G003082F00AtanRatio q11EdgeS003G003082F00AtanIndex q11EdgeS003G003082F00AtanSeries q11EdgeS003G003082F00AtanShifted
    q11EdgeS003G003082F00AtanIndex_exact q11EdgeS003G003082F00AtanRatio_exact q11EdgeS003G003082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00AtanSeries.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a36e934e97b6bfef
  have hBridge5 : q11EdgeS003G003082F00AtanSeries.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4762594ac813091c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082F00AtanSeries.lo) = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082F00AtanSeries.hi) = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082F00AtanShifted.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77a8f6d87426c51d
  have hBridge17 : q11EdgeS003G003082F00AtanShifted.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b7c955666b21ba8
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082F00AtanSeries.lo) = q11EdgeS003G003082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082F00AtanSeries.hi) = q11EdgeS003G003082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a875e0fc1a606c07 : q11EdgeS003G003082F00AtanPositive.lo = N3.frac (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42603577757817e6 : q11EdgeS003G003082F00AtanPositive.hi = N3.frac (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G003082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082F00AtanPositive_exact : atanP q11EdgeS003G003082F00AtanMagnitude = q11EdgeS003G003082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082F00AtanMagnitude q11EdgeS003G003082F00AtanReduced q11EdgeS003G003082F00AtanShifted q11EdgeS003G003082F00AtanPositive
    q11EdgeS003G003082F00AtanReduced_exact q11EdgeS003G003082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00AtanMagnitude = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (1 : Int) * 22663279837500000000 < (303078901304607115823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280415621467107115822 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082F00AtanShifted.lo = N3.frac (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_77a8f6d87426c51d
  have hBridge24 : q11EdgeS003G003082F00AtanShifted.hi = N3.frac (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5b7c955666b21ba8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (171958638427262205106146412262170803054724586991478673224945977460691509966112972637226153357153765951943102502490169272654097900660396065020918374931427 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F00AtanShifted.hi) = N3.frac (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (171958638425166006214115432894421496976580456066354665235359144107085483475730674699331932323479263840960616066988664121449004289433605865211337664816157 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F00AtanShifted.lo) = N3.frac (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082F00AtanPositive.lo = N3.frac (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a875e0fc1a606c07
  have hBridge46 : q11EdgeS003G003082F00AtanPositive.hi = N3.frac (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42603577757817e6
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082F00AtanShifted.hi) = q11EdgeS003G003082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082F00AtanShifted.lo) = q11EdgeS003G003082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082F00AtanValue_exact : atanI q11EdgeS003G003082F00AtanArgument = q11EdgeS003G003082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082F00AtanArgument q11EdgeS003G003082F00AtanMagnitude q11EdgeS003G003082F00AtanPositive q11EdgeS003G003082F00AtanValue
    q11EdgeS003G003082F00AtanMagnitude_exact q11EdgeS003G003082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00AtanArgument = N3.frac (303078901304607115823) (22663279837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (22663279837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22663279837499999999 rfl
  have hInt7 : (0 : Int) * 22663279837500000000 ≤ (303078901304607115823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303078901304607115823 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082F00AtanPositive.lo = N3.frac (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a875e0fc1a606c07
  have hBridge10 : q11EdgeS003G003082F00AtanPositive.hi = N3.frac (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42603577757817e6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1645043561411 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9276080243108089049541190924725768840682942370433990672479943560457955651347577898532499389872792754390462219806655042405499842037418254466086808731384978296052645888 rfl
  have hInt13 : (65746419705528076938669775692783311955270753673274704960728073331487749488358433925301905173701355604512217551415908369616398182199911953779965324339430962036505102313 : Int) * 1099511627776 < ((1645043561411 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34667408334699370345016323830284598735081308672173392293285908079018566215882529088442246989031893445889039065307020372696204553110563249165738496868615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G003082F00AtanPositive.lo) = N3.frac (1645043561411) 1099511627776 := root129_rdn_cert (1645043561411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1645043561413 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9293068895088037367031318113761388261448262886529888473963692464386732727603629497548416949495711590330752203412618417822756322282992265136501910826226466087675887615 rfl
  have hInt17 : (65746419705568058759797676793657069598277479291123319573066482320038303693119176520022233588275743560692332189749288023747165302487075297740269620967943200792457197591 : Int) * 1099511627776 ≤ (1645043561413 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34650419682719422027526196641248979314315988156077494491802159175089789139626477489426329429408974609948749081701056997278948072864989238495323394773773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G003082F00AtanPositive.hi) = N3.frac (1645043561413) 1099511627776 := root129_rup_cert (1645043561413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082F00AtanValue.lo = N3.frac (1645043561411) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G003082F00AtanValue.hi = N3.frac (1645043561413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645043561411 : Int) * 1099511627776 = (1645043561411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082F00AtanPositive.lo) = q11EdgeS003G003082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645043561413 : Int) * 1099511627776 = (1645043561413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082F00AtanPositive.hi) = q11EdgeS003G003082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082F00 : EV := ⟨⟨((275325589087 : Rat) / 549755813888), ((275325589089 : Rat) / 549755813888)⟩, ⟨((1167464783705 : Rat) / 1099511627776), ((583732391853 : Rat) / 549755813888)⟩, ⟨((1645043561411 : Rat) / 1099511627776), ((1645043561413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G003082F00AtU_exact : edge q11EdgeS003G003082F00U q11EdgeS003G003082Y = q11EdgeS003G003082F00 := by
  refine q11Edge082_exact q11EdgeS003G003082F00U q11EdgeS003G003082Y q11EdgeS003G003082F00LogArgument q11EdgeS003G003082F00AtanArgument q11EdgeS003G003082F00LogValue q11EdgeS003G003082F00AtanValue q11EdgeS003G003082F00
    q11EdgeS003G003082F00LogArgument_exact q11EdgeS003G003082F00AtanArgument_exact q11EdgeS003G003082F00LogValue_exact q11EdgeS003G003082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082F00U = N3.frac (909236703913821347469) (315320765905721405000) := rfl
  have hBridge5 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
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
  have hInt17 : 0 < (315320765905721405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315320765905721404999 rfl
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (909236703913821347469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909236703913821347469 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082F00LogValue.lo = N3.frac (1167464783705) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G003082F00LogValue.hi = N3.frac (583732391853) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1167464783705 : Int) * (1099511627776 : Int) = (1167464783705 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) = N3.frac (1167464783705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (583732391853 : Int) * (549755813888 : Int) = (583732391853 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) = N3.frac (583732391853) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082F00AtanValue.lo = N3.frac (1645043561411) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G003082F00AtanValue.hi = N3.frac (1645043561413) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1167464783705 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (67953155929 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) - (1 : Rat)) = N3.frac (67953155929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (909236703913821347469 : Int) * (67953155929 : Int) * (346698848592574784963115745280000 : Int) = (61785503517425906602809846493701 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) - (1 : Rat))) = N3.frac (61785503517425906602809846493701) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (1645043561411 : Int) * (2166867803703592406019473408 : Int) = (699039048321283300325859375 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.lo) = N3.frac (699039048321283300325859375) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((61785503517425906602809846493701 : Int) * 2166867803703592406019473408 + (699039048321283300325859375 : Int) * 346698848592574784963115745280000) * (346698848592574784963115745280000 : Int) = (173631751248831234654947346493701 : Int) * 346698848592574784963115745280000 * 2166867803703592406019473408 := rfl
  have hBridge57 : ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.lo)) = N3.frac (173631751248831234654947346493701) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((583732391853 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (33976577965 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) - (1 : Rat)) = N3.frac (33976577965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34669884859257478496311574528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (909236703913821347469 : Int) * (33976577965 : Int) * (34669884859257478496311574528000 : Int) = (6178550351833514330672366784117 : Int) * 315320765905721405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) - (1 : Rat))) = N3.frac (6178550351833514330672366784117) (34669884859257478496311574528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (1645043561413 : Int) * (2166867803703592406019473408 : Int) = (699039048322133173319765625 : Int) * 63064153181144281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.hi) = N3.frac (699039048322133173319765625) (2166867803703592406019473408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34669884859257478496311574528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2166867803703592406019473408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34669884859257478496311574528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6178550351833514330672366784117 : Int) * 2166867803703592406019473408 + (699039048322133173319765625 : Int) * 34669884859257478496311574528000) * (34669884859257478496311574528000 : Int) = (17363175124987645103788616784117 : Int) * 34669884859257478496311574528000 * 2166867803703592406019473408 := rfl
  have hBridge77 : ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.hi)) = N3.frac (17363175124987645103788616784117) (34669884859257478496311574528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346698848592574784963115745280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (550651178174 : Int) * 346698848592574784963115745280000 ≤ (173631751248831234654947346493701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129404584828594362498993121918976 rfl
  have hInt80 : (173631751248831234654947346493701 : Int) * 1099511627776 < ((550651178174 : Int)+1) * 346698848592574784963115745280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217294263763980422464122623361023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.lo))) = N3.frac (550651178174) 1099511627776 := root129_rdn_cert (550651178174 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34669884859257478496311574528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((550651178178 : Int)-1) * 34669884859257478496311574528000 < (17363175124987645103788616784117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23853560563407642198814377377791 rfl
  have hInt84 : (17363175124987645103788616784117 : Int) * 1099511627776 ≤ (550651178178 : Int) * 34669884859257478496311574528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10816324295849836297497197150208 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.hi))) = N3.frac (550651178178) 1099511627776 := root129_rup_cert (550651178178 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082F00.g.lo = N3.frac (275325589087) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (550651178174 : Int) * 549755813888 = (275325589087 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.lo))) = q11EdgeS003G003082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082F00.g.hi = N3.frac (275325589089) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (550651178178 : Int) * 549755813888 = (275325589089 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082F00AtanValue.hi))) = q11EdgeS003G003082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082F00.l.lo = N3.frac (1167464783705) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1167464783705 : Int) * 1099511627776 = (1167464783705 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.lo) = q11EdgeS003G003082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082F00.l.hi = N3.frac (583732391853) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (583732391853 : Int) * 549755813888 = (583732391853 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082F00LogValue.hi) = q11EdgeS003G003082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082F00.a.lo = N3.frac (1645043561411) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645043561411 : Int) * 1099511627776 = (1645043561411 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G003082F00AtanValue.lo = q11EdgeS003G003082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082F00.a.hi = N3.frac (1645043561413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645043561413 : Int) * 1099511627776 = (1645043561413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G003082F00AtanValue.hi = q11EdgeS003G003082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082F00_exact : edge (q11EdgeS003G003082X + frequencyEdge 0) q11EdgeS003G003082Y = q11EdgeS003G003082F00 := by
  rw [q11EdgeS003G003082F00U_exact]
  exact q11EdgeS003G003082F00AtU_exact

end Li2Lean.P0.Q11Data
end
