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
def q11EdgeS003G003082P00U : Rat := ((672746129484530293719 : Rat) / 315320765905721405000)
def q11EdgeS003G003082P00LogArgument : Rat := ((457209973013351906437806383033420410850961 : Rat) / 99427185411370758423280913475174025000000)
def q11EdgeS003G003082P00AtanArgument : Rat := ((74749569942725588191 : Rat) / 7554426612500000000)
theorem q11EdgeS003G003082P00U_exact : q11EdgeS003G003082X - pinnedEdge 0 = q11EdgeS003G003082P00U := by
  have hBridge1 : q11EdgeS003G003082X = N3.frac (751576320960960644969) (315320765905721405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751576320960960644969 : Int) * 32 - (8 : Int) * 315320765905721405000) * (315320765905721405000 : Int) = (672746129484530293719 : Int) * 315320765905721405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G003082X - pinnedEdge 0) = N3.frac (672746129484530293719) (315320765905721405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G003082P00U = N3.frac (672746129484530293719) (315320765905721405000) := rfl
  have hInt9 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (672746129484530293719 : Int) * 315320765905721405000 = (672746129484530293719 : Int) * 315320765905721405000 := rfl
  have hBridge12 : (q11EdgeS003G003082X - pinnedEdge 0) = q11EdgeS003G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G003082P00LogArgument_exact : q11EdgeS003G003082P00U ^ 2 + q11EdgeS003G003082Y ^ 2 = q11EdgeS003G003082P00LogArgument := by
  have hBridge1 : q11EdgeS003G003082P00U = N3.frac (672746129484530293719) (315320765905721405000) := rfl
  have hInt2 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (672746129484530293719 : Int) * (672746129484530293719 : Int) * (99427185411370758423280913475174025000000 : Int) = (452587354736416400200150133033420410850961 : Int) * 315320765905721405000 * 315320765905721405000 := rfl
  have hBridge6 : (q11EdgeS003G003082P00U * q11EdgeS003G003082P00U) = N3.frac (452587354736416400200150133033420410850961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00U ^ 2) = (q11EdgeS003G003082P00U * q11EdgeS003G003082P00U) := pow_two q11EdgeS003G003082P00U
  have hBridge8 : (q11EdgeS003G003082P00U ^ 2) = N3.frac (452587354736416400200150133033420410850961) (99427185411370758423280913475174025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((452587354736416400200150133033420410850961 : Int) * 3977087416454830336931236539006961 + (184904731077420249506250000000000 : Int) * 99427185411370758423280913475174025000000) * (99427185411370758423280913475174025000000 : Int) = (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 * 3977087416454830336931236539006961 := rfl
  have hBridge21 : ((q11EdgeS003G003082P00U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G003082P00LogArgument = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := rfl
  have hInt23 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 = (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 := rfl
  have hBridge26 : ((q11EdgeS003G003082P00U ^ 2) + (q11EdgeS003G003082Y ^ 2)) = q11EdgeS003G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G003082P00AtanArgument_exact : q11EdgeS003G003082P00U / q11EdgeS003G003082Y = q11EdgeS003G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G003082P00U = N3.frac (672746129484530293719) (315320765905721405000) := rfl
  have hBridge2 : q11EdgeS003G003082Y = N3.frac (13597967902500000) (63064153181144281) := rfl
  have hInt3 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13597967902500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (672746129484530293719 : Int) * 63064153181144281 * (7554426612500000000 : Int) = (74749569942725588191 : Int) * 315320765905721405000 * (13597967902500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G003082P00U / q11EdgeS003G003082Y) = N3.frac (74749569942725588191) (7554426612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G003082P00AtanArgument = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hInt10 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (74749569942725588191 : Int) * 7554426612500000000 = (74749569942725588191 : Int) * 7554426612500000000 := rfl
  have hBridge13 : (q11EdgeS003G003082P00U / q11EdgeS003G003082Y) = q11EdgeS003G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G003082P00LogK : Int := 2
def q11EdgeS003G003082P00LogDown : Rat := ((1264009635753 : Rat) / 1099511627776)
def q11EdgeS003G003082P00LogUp : Rat := ((632004817877 : Rat) / 549755813888)
def q11EdgeS003G003082P00LogY : Rat := ((164498007977 : Rat) / 2363521263529)
theorem q11EdgeS003G003082P00LogK_exact : logRed q11EdgeS003G003082P00LogArgument = q11EdgeS003G003082P00LogK := by
  have hBridge1 : q11EdgeS003G003082P00LogArgument = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := rfl
  have hInt2 : (99427185411370758423280913475174025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (43511378687209316532905019011640967294641 : Int) * 457209973013351906437806383033420410850961 + (-200084475820609869901482627444291065978033 : Int) * 99427185411370758423280913475174025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G003082P00LogArgument.num = (457209973013351906437806383033420410850961 : Int) ∧ q11EdgeS003G003082P00LogArgument.den = (99427185411370758423280913475174025000000 : Nat) := N3.canonical hInt2 (43511378687209316532905019011640967294641) (-200084475820609869901482627444291065978033) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 457209973013351906437806383033420410850961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (457209973013351906437806383033420410850961 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 457209973013351906437806383033420410850961 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99427185411370758423280913475174025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99427185411370758423280913475174025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99427185411370758423280913475174025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457209973013351906437806383033420410850961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G003082P00LogArgument / pow2z (2 : Int)) = N3.frac (457209973013351906437806383033420410850961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (397708741645483033693123653900696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397708741645483033693123653900696099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (457209973013351906437806383033420410850961 : Int) * 3 ≤ (4 : Int) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219205047541876415459075466502523167447117 rfl
  have hBridge42 : (q11EdgeS003G003082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (397708741645483033693123653900696100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397708741645483033693123653900696099999999 rfl
  have hInt45 : (2 : Int) * 397708741645483033693123653900696100000000 ≤ (457209973013351906437806383033420410850961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576212435749089651927171841298869032552883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G003082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G003082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 457209973013351906437806383033420410850961 : Int) - (Nat.log2 99427185411370758423280913475174025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G003082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G003082P00LogDown_exact : rdn (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK) = q11EdgeS003G003082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogArgument = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457209973013351906437806383033420410850961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK) = N3.frac (457209973013351906437806383033420410850961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1264009635753 : Int) * 397708741645483033693123653900696100000000 ≤ (457209973013351906437806383033420410850961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240595153158693767991709549535159143892736 rfl
  have hInt18 : (457209973013351906437806383033420410850961 : Int) * 1099511627776 < ((1264009635753 : Int)+1) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157113588486789265701414104365536956107263 rfl
  have hBridge19 : (rdn (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK)) = N3.frac (1264009635753) 1099511627776 := root129_rdn_cert (1264009635753 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P00LogDown = N3.frac (1264009635753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264009635753 : Int) * 1099511627776 = (1264009635753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK)) = q11EdgeS003G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P00LogUp_exact : rup (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK) = q11EdgeS003G003082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G003082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G003082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogArgument = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := rfl
  have hInt10 : (99427185411370758423280913475174025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (397708741645483033693123653900696100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457209973013351906437806383033420410850961 : Int) * 1 * (397708741645483033693123653900696100000000 : Int) = (457209973013351906437806383033420410850961 : Int) * 99427185411370758423280913475174025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK) = N3.frac (457209973013351906437806383033420410850961) (397708741645483033693123653900696100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (397708741645483033693123653900696100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1264009635754 : Int)-1) * 397708741645483033693123653900696100000000 < (457209973013351906437806383033420410850961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240595153158693767991709549535159143892735 rfl
  have hInt18 : (457209973013351906437806383033420410850961 : Int) * 1099511627776 ≤ (1264009635754 : Int) * 397708741645483033693123653900696100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157113588486789265701414104365536956107264 rfl
  have hBridge19 : (rup (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK)) = N3.frac (1264009635754) 1099511627776 := root129_rup_cert (1264009635754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G003082P00LogUp = N3.frac (632004817877) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1264009635754 : Int) * 549755813888 = (632004817877 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G003082P00LogArgument / pow2z q11EdgeS003G003082P00LogK)) = q11EdgeS003G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G003082P00LogY_exact : logCoordinate q11EdgeS003G003082P00LogDown = q11EdgeS003G003082P00LogY := by
  have hBridge1 : q11EdgeS003G003082P00LogDown = N3.frac (1264009635753) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1264009635753 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (164498007977 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G003082P00LogDown - (1 : Rat)) = N3.frac (164498007977) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1264009635753 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2363521263529 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G003082P00LogDown + (1 : Rat)) = N3.frac (2363521263529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164498007977 : Int) * 1099511627776 * (2363521263529 : Int) = (164498007977 : Int) * 1099511627776 * (2363521263529 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G003082P00LogDown - (1 : Rat)) / (q11EdgeS003G003082P00LogDown + (1 : Rat))) = N3.frac (164498007977) (2363521263529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G003082P00LogDown = ((q11EdgeS003G003082P00LogDown - (1 : Rat)) / (q11EdgeS003G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G003082P00LogDown = N3.frac (164498007977) (2363521263529) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt23 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (164498007977 : Int) * 2363521263529 = (164498007977 : Int) * 2363521263529 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G003082P00LogDown = q11EdgeS003G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G003082P00LogH0 : Rat := ((18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108 : Rat) / 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465)
def q11EdgeS003G003082P00LogH1 : Rat := ((1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867 : Rat) / 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865)
def q11EdgeS003G003082P00LogH2 : Rat := ((121226073986276193704843105584794390090052522165238271851431062360414951192928 : Rat) / 604032521283985877154357552536324806605870846046895427774257219150053228142265)
def q11EdgeS003G003082P00LogH3 : Rat := ((3101079193837198949808034521252618121969126693442255 : Rat) / 21625755563503512732696631786301130377547126735803733)
def q11EdgeS003G003082P00LogH4 : Rat := ((61692096746346537721565012 : Rat) / 553037043552218345887850259)
def q11EdgeS003G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P00LogP1 : Rat := ((27059594628401155632529 : Rat) / 5586232763153720665533841)
def q11EdgeS003G003082P00LogP2 : Rat := ((732221661453396675982108266749933742082935841 : Rat) / 31205996484132053005334245001877533012333516213281)
def q11EdgeS003G003082P00LogP3 : Rat := ((19813621337063302209510286120070046810658377742966382221273679571889 : Rat) / 174323959966518290665038254700238039424493750662884683340333973780679142321)
def q11EdgeS003G003082P00LogP4 : Rat := ((536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281 : Rat) / 973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961)
def q11EdgeS003G003082P00LogP5 : Rat := ((14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649 : Rat) / 5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201)
def q11EdgeS003G003082P00LogP6 : Rat := ((392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321 : Rat) / 30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041)
theorem q11EdgeS003G003082P00LogH6_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 6 0 = q11EdgeS003G003082P00LogH6 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G003082P00LogH5_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 5 1 = q11EdgeS003G003082P00LogH5 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5586232763153720665533841 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH6)) = q11EdgeS003G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 5 0 q11EdgeS003G003082P00LogH6 q11EdgeS003G003082P00LogH5 q11EdgeS003G003082P00LogH6_exact hBridge32
theorem q11EdgeS003G003082P00LogH4_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 4 2 = q11EdgeS003G003082P00LogH4 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH4 = N3.frac (61692096746346537721565012) (553037043552218345887850259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61448560394690927320872251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (1 : Int) * (61448560394690927320872251 : Int) = (27059594628401155632529 : Int) * 5586232763153720665533841 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH5) = N3.frac (27059594628401155632529) (61448560394690927320872251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61448560394690927320872251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (553037043552218345887850259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61448560394690927320872251 + (27059594628401155632529 : Int) * 9) * (553037043552218345887850259 : Int) = (61692096746346537721565012 : Int) * 9 * 61448560394690927320872251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH5)) = N3.frac (61692096746346537721565012) (553037043552218345887850259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (553037043552218345887850259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (553037043552218345887850259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61692096746346537721565012 : Int) * 553037043552218345887850259 = (61692096746346537721565012 : Int) * 553037043552218345887850259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH5)) = q11EdgeS003G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 4 1 q11EdgeS003G003082P00LogH5 q11EdgeS003G003082P00LogH4 q11EdgeS003G003082P00LogH5_exact hBridge32
theorem q11EdgeS003G003082P00LogH3_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 3 3 = q11EdgeS003G003082P00LogH3 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH3 = N3.frac (3101079193837198949808034521252618121969126693442255) (21625755563503512732696631786301130377547126735803733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH4 = N3.frac (61692096746346537721565012) (553037043552218345887850259) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (553037043552218345887850259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3089393651929073247528090255185875768221018105114819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (61692096746346537721565012 : Int) * (3089393651929073247528090255185875768221018105114819 : Int) = (1669363129732243182849180866677479106872655475348 : Int) * 5586232763153720665533841 * 553037043552218345887850259 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH4) = N3.frac (1669363129732243182849180866677479106872655475348) (3089393651929073247528090255185875768221018105114819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3089393651929073247528090255185875768221018105114819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21625755563503512732696631786301130377547126735803733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3089393651929073247528090255185875768221018105114819 + (1669363129732243182849180866677479106872655475348 : Int) * 7) * (21625755563503512732696631786301130377547126735803733 : Int) = (3101079193837198949808034521252618121969126693442255 : Int) * 7 * 3089393651929073247528090255185875768221018105114819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH4)) = N3.frac (3101079193837198949808034521252618121969126693442255) (21625755563503512732696631786301130377547126735803733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21625755563503512732696631786301130377547126735803733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21625755563503512732696631786301130377547126735803733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3101079193837198949808034521252618121969126693442255 : Int) * 21625755563503512732696631786301130377547126735803733 = (3101079193837198949808034521252618121969126693442255 : Int) * 21625755563503512732696631786301130377547126735803733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH4)) = q11EdgeS003G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 3 2 q11EdgeS003G003082P00LogH4 q11EdgeS003G003082P00LogH3 q11EdgeS003G003082P00LogH4_exact hBridge32
theorem q11EdgeS003G003082P00LogH2_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 2 4 = q11EdgeS003G003082P00LogH2 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH2 = N3.frac (121226073986276193704843105584794390090052522165238271851431062360414951192928) (604032521283985877154357552536324806605870846046895427774257219150053228142265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH3 = N3.frac (3101079193837198949808034521252618121969126693442255) (21625755563503512732696631786301130377547126735803733) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21625755563503512732696631786301130377547126735803733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (120806504256797175430871510507264961321174169209379085554851443830010645628453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (3101079193837198949808034521252618121969126693442255 : Int) * (120806504256797175430871510507264961321174169209379085554851443830010645628453 : Int) = (83913945895803654794319015505885753775670591171837259315923706080861112895 : Int) * 5586232763153720665533841 * 21625755563503512732696631786301130377547126735803733 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH3) = N3.frac (83913945895803654794319015505885753775670591171837259315923706080861112895) (120806504256797175430871510507264961321174169209379085554851443830010645628453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (120806504256797175430871510507264961321174169209379085554851443830010645628453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (604032521283985877154357552536324806605870846046895427774257219150053228142265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 120806504256797175430871510507264961321174169209379085554851443830010645628453 + (83913945895803654794319015505885753775670591171837259315923706080861112895 : Int) * 5) * (604032521283985877154357552536324806605870846046895427774257219150053228142265 : Int) = (121226073986276193704843105584794390090052522165238271851431062360414951192928 : Int) * 5 * 120806504256797175430871510507264961321174169209379085554851443830010645628453 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH3)) = N3.frac (121226073986276193704843105584794390090052522165238271851431062360414951192928) (604032521283985877154357552536324806605870846046895427774257219150053228142265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (604032521283985877154357552536324806605870846046895427774257219150053228142265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (604032521283985877154357552536324806605870846046895427774257219150053228142265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121226073986276193704843105584794390090052522165238271851431062360414951192928 : Int) * 604032521283985877154357552536324806605870846046895427774257219150053228142265 = (121226073986276193704843105584794390090052522165238271851431062360414951192928 : Int) * 604032521283985877154357552536324806605870846046895427774257219150053228142265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH3)) = q11EdgeS003G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 2 3 q11EdgeS003G003082P00LogH3 q11EdgeS003G003082P00LogH2 q11EdgeS003G003082P00LogH3_exact hBridge32
theorem q11EdgeS003G003082P00LogH1_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 1 5 = q11EdgeS003G003082P00LogH1 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH1 = N3.frac (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867) (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH2 = N3.frac (121226073986276193704843105584794390090052522165238271851431062360414951192928) (604032521283985877154357552536324806605870846046895427774257219150053228142265) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (604032521283985877154357552536324806605870846046895427774257219150053228142265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (121226073986276193704843105584794390090052522165238271851431062360414951192928 : Int) * (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) = (3280328420461200359288831896416099940516894591021318258131015540760777096886067403907491694951554912 : Int) * 5586232763153720665533841 * 604032521283985877154357552536324806605870846046895427774257219150053228142265 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH2) = N3.frac (3280328420461200359288831896416099940516894591021318258131015540760777096886067403907491694951554912) (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 + (3280328420461200359288831896416099940516894591021318258131015540760777096886067403907491694951554912 : Int) * 3) * (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) = (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867 : Int) * 3 * 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH2)) = N3.frac (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867) (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867 : Int) * 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 = (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867 : Int) * 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH2)) = q11EdgeS003G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 1 4 q11EdgeS003G003082P00LogH2 q11EdgeS003G003082P00LogH1 q11EdgeS003G003082P00LogH2_exact hBridge32
theorem q11EdgeS003G003082P00LogH0_exact : hsum (q11EdgeS003G003082P00LogY ^ 2) 0 6 = q11EdgeS003G003082P00LogH0 := by
  have hBridge1 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt2 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge6 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge8 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G003082P00LogH0 = N3.frac (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108) (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G003082P00LogH1 = N3.frac (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867) (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865) := rfl
  have hInt19 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27059594628401155632529 : Int) * (1128035748556110872147563383988566712454173636079251752761191658965006559733375578461208910285258184867 : Int) * (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) = (30524190082273414406763951624031130663674630809468015798183694074259847305981916975181797636910633855715597655450395800738643 : Int) * 5586232763153720665533841 * 3374266260406949015364823656276451837540970224464691303509181930272737347909468533171904255770919889865 := rfl
  have hBridge23 : ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH1) = N3.frac (30524190082273414406763951624031130663674630809468015798183694074259847305981916975181797636910633855715597655450395800738643) (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 + (30524190082273414406763951624031130663674630809468015798183694074259847305981916975181797636910633855715597655450395800738643 : Int) * 1) * (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) = (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108 : Int) * 1 * 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH1)) = N3.frac (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108) (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108 : Int) * 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 = (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108 : Int) * 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G003082P00LogY ^ 2) * q11EdgeS003G003082P00LogH1)) = q11EdgeS003G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 0 5 q11EdgeS003G003082P00LogH1 q11EdgeS003G003082P00LogH0 q11EdgeS003G003082P00LogH1_exact hBridge32
theorem q11EdgeS003G003082P00LogP0_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P00LogP0 := by
  have hBridge1 : q11EdgeS003G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G003082P00LogP1_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P00LogP1 := by
  have hBridge1 : q11EdgeS003G003082P00LogP1 = N3.frac (27059594628401155632529) (5586232763153720665533841) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27059594628401155632529 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 1 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP0 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27059594628401155632529 : Int) * 5586232763153720665533841 = (27059594628401155632529 : Int) * 5586232763153720665533841 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP0 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 0 q11EdgeS003G003082P00LogP0 q11EdgeS003G003082P00LogP1 q11EdgeS003G003082P00LogP0_exact hBridge19
theorem q11EdgeS003G003082P00LogP2_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P00LogP2 := by
  have hBridge1 : q11EdgeS003G003082P00LogP2 = N3.frac (732221661453396675982108266749933742082935841) (31205996484132053005334245001877533012333516213281) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP1 = N3.frac (27059594628401155632529) (5586232763153720665533841) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31205996484132053005334245001877533012333516213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27059594628401155632529 : Int) * (27059594628401155632529 : Int) * (31205996484132053005334245001877533012333516213281 : Int) = (732221661453396675982108266749933742082935841 : Int) * 5586232763153720665533841 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP1 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (732221661453396675982108266749933742082935841) (31205996484132053005334245001877533012333516213281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31205996484132053005334245001877533012333516213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31205996484132053005334245001877533012333516213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732221661453396675982108266749933742082935841 : Int) * 31205996484132053005334245001877533012333516213281 = (732221661453396675982108266749933742082935841 : Int) * 31205996484132053005334245001877533012333516213281 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP1 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 1 q11EdgeS003G003082P00LogP1 q11EdgeS003G003082P00LogP2 q11EdgeS003G003082P00LogP1_exact hBridge19
theorem q11EdgeS003G003082P00LogP3_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P00LogP3 := by
  have hBridge1 : q11EdgeS003G003082P00LogP3 = N3.frac (19813621337063302209510286120070046810658377742966382221273679571889) (174323959966518290665038254700238039424493750662884683340333973780679142321) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP2 = N3.frac (732221661453396675982108266749933742082935841) (31205996484132053005334245001877533012333516213281) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (31205996484132053005334245001877533012333516213281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (174323959966518290665038254700238039424493750662884683340333973780679142321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (732221661453396675982108266749933742082935841 : Int) * (27059594628401155632529 : Int) * (174323959966518290665038254700238039424493750662884683340333973780679142321 : Int) = (19813621337063302209510286120070046810658377742966382221273679571889 : Int) * 31205996484132053005334245001877533012333516213281 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP2 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (19813621337063302209510286120070046810658377742966382221273679571889) (174323959966518290665038254700238039424493750662884683340333973780679142321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (174323959966518290665038254700238039424493750662884683340333973780679142321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (174323959966518290665038254700238039424493750662884683340333973780679142321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19813621337063302209510286120070046810658377742966382221273679571889 : Int) * 174323959966518290665038254700238039424493750662884683340333973780679142321 = (19813621337063302209510286120070046810658377742966382221273679571889 : Int) * 174323959966518290665038254700238039424493750662884683340333973780679142321 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP2 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 2 q11EdgeS003G003082P00LogP2 q11EdgeS003G003082P00LogP3 q11EdgeS003G003082P00LogP2_exact hBridge19
theorem q11EdgeS003G003082P00LogP4_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P00LogP4 := by
  have hBridge1 : q11EdgeS003G003082P00LogP4 = N3.frac (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281) (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP3 = N3.frac (19813621337063302209510286120070046810658377742966382221273679571889) (174323959966518290665038254700238039424493750662884683340333973780679142321) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (174323959966518290665038254700238039424493750662884683340333973780679142321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19813621337063302209510286120070046810658377742966382221273679571889 : Int) * (27059594628401155632529 : Int) * (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 : Int) = (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281 : Int) * 174323959966518290665038254700238039424493750662884683340333973780679142321 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP3 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281) (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281 : Int) * 973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 = (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281 : Int) * 973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP3 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 3 q11EdgeS003G003082P00LogP3 q11EdgeS003G003082P00LogP4 q11EdgeS003G003082P00LogP3_exact hBridge19
theorem q11EdgeS003G003082P00LogP5_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P00LogP5 := by
  have hBridge1 : q11EdgeS003G003082P00LogP5 = N3.frac (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649) (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP4 = N3.frac (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281) (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (536148561501572655564564788514559983769228440386884181761784661502038747180972397722377281 : Int) * (27059594628401155632529 : Int) * (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 : Int) = (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649 : Int) * 973814216567662053496341603542987543301867308647818558011307916384628383235055853729265297480784961 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP4 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649) (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649 : Int) * 5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 = (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649 : Int) * 5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP4 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 4 q11EdgeS003G003082P00LogP4 q11EdgeS003G003082P00LogP5 q11EdgeS003G003082P00LogP4_exact hBridge19
theorem q11EdgeS003G003082P00LogP6_exact : (q11EdgeS003G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P00LogP6 := by
  have hBridge1 : q11EdgeS003G003082P00LogP6 = N3.frac (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321) (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041) := rfl
  have hBridge2 : q11EdgeS003G003082P00LogP5 = N3.frac (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649) (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201) := rfl
  have hBridge3 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hInt4 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge8 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge10 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge9.trans hBridge8
  have hInt11 : (5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14507962734832962059385268495117796675920740521812806255029060495483479425750831346073169406178456485097134173649 : Int) * (27059594628401155632529 : Int) * (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 : Int) = (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321 : Int) * 5439952881815146539030219149897214377958107257867148608773099472441775021261113040476811574588093155596731047599358789365201 * 5586232763153720665533841 := rfl
  have hBridge15 : (q11EdgeS003G003082P00LogP5 * (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321) (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321 : Int) * 30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 = (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321 : Int) * 30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 := rfl
  have hBridge19 : (q11EdgeS003G003082P00LogP5 * (q11EdgeS003G003082P00LogY ^ 2)) = q11EdgeS003G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00LogY ^ 2) 5 q11EdgeS003G003082P00LogP5 q11EdgeS003G003082P00LogP6 q11EdgeS003G003082P00LogP5_exact hBridge19
def q11EdgeS003G003082P00LogPositive : QI := ⟨((419385943259 : Rat) / 274877906944), ((838771886519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P00LogPositive_exact : logPos q11EdgeS003G003082P00LogArgument q11EdgeS003G003082P00LogK = q11EdgeS003G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G003082P00LogArgument q11EdgeS003G003082P00LogK q11EdgeS003G003082P00LogDown q11EdgeS003G003082P00LogUp q11EdgeS003G003082P00LogY q11EdgeS003G003082P00LogH0 q11EdgeS003G003082P00LogP6 q11EdgeS003G003082P00LogPositive
    q11EdgeS003G003082P00LogDown_exact q11EdgeS003G003082P00LogUp_exact q11EdgeS003G003082P00LogY_exact q11EdgeS003G003082P00LogH0_exact q11EdgeS003G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00LogDown = N3.frac (1264009635753) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P00LogUp = N3.frac (632004817877) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G003082P00LogY = N3.frac (164498007977) (2363521263529) := rfl
  have hBridge7 : q11EdgeS003G003082P00LogH0 = N3.frac (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108) (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465) := rfl
  have hBridge8 : q11EdgeS003G003082P00LogP6 = N3.frac (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321) (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1264009635753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1264009635752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2363521263529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2363521263528 rfl
  have hInt15 : (0 : Int) * 2363521263529 ≤ (164498007977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164498007977 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (164498007977 : Int) * (18879960925571756172146473306017878950288516279319137945196973366085010295975738602227333903584653417998388677587228600951160108 : Int) * (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) = (3105715962940151050091649551105746613669180737366933913837775113610508564927544179587658802439310866848679256058890411512586485233188181516 : Int) * 2363521263529 * 18849436735489482757739709354393847819624841648509669929398789672010750448669756685252152105947742784142673079931778205150421465 := rfl
  have hBridge21 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0) = N3.frac (3105715962940151050091649551105746613669180737366933913837775113610508564927544179587658802439310866848679256058890411512586485233188181516) (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3105715962940151050091649551105746613669180737366933913837775113610508564927544179587658802439310866848679256058890411512586485233188181516 : Int) * (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) = (6211431925880302100183299102211493227338361474733867827675550227221017129855088359175317604878621733697358512117780823025172970466376363032 : Int) * 1 * 44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) = N3.frac (6211431925880302100183299102211493227338361474733867827675550227221017129855088359175317604878621733697358512117780823025172970466376363032) (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71824676648052748495634016482906433290308356227991676225592551123495591877183205381238428515761818525309549729131926558373785384725148149542587121248180251047689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (164498007977 : Int) * (392579590488530159587068505948918531003004602851721527247687061182440488582138002095442376197742093886917463975399742479007346319028321 : Int) * (71824676648052748495634016482906433290308356227991676225592551123495591877183205381238428515761818525309549729131926558373785384725148149542587121248180251047689 : Int) = (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 2363521263529 * 30388843018408271683442029081659080426944609502393115470282356008453741399114790270074547014088945454457076142548810773683936384136665921052173267041 := rfl
  have hBridge31 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) = N3.frac (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617) (71824676648052748495634016482906433290308356227991676225592551123495591877183205381238428515761818525309549729131926558373785384725148149542587121248180251047689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2363521263529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (164498007977 : Int) * (164498007977 : Int) * (5586232763153720665533841 : Int) = (27059594628401155632529 : Int) * 2363521263529 * 2363521263529 := rfl
  have hBridge36 : (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) = N3.frac (27059594628401155632529) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G003082P00LogY ^ 2) = (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogY) := pow_two q11EdgeS003G003082P00LogY
  have hBridge38 : (q11EdgeS003G003082P00LogY ^ 2) = N3.frac (27059594628401155632529) (5586232763153720665533841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5586232763153720665533841 - (27059594628401155632529 : Int) * 1) * (5586232763153720665533841 : Int) = (5559173168525319509901312 : Int) * 1 * 5586232763153720665533841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2)) = N3.frac (5559173168525319509901312) (5586232763153720665533841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71824676648052748495634016482906433290308356227991676225592551123495591877183205381238428515761818525309549729131926558373785384725148149542587121248180251047689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5586232763153720665533841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71476759417100298116123696735152820825211245963868974902129692753452917816660394324542177706665065787372006783886593323583746108018069334671441065424923444379648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5559173168525319509901312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 5586232763153720665533841 * (71476759417100298116123696735152820825211245963868974902129692753452917816660394324542177706665065787372006783886593323583746108018069334671441065424923444379648 : Int) = (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 71824676648052748495634016482906433290308356227991676225592551123495591877183205381238428515761818525309549729131926558373785384725148149542587121248180251047689 * (5559173168525319509901312 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))) = N3.frac (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617) (71476759417100298116123696735152820825211245963868974902129692753452917816660394324542177706665065787372006783886593323583746108018069334671441065424923444379648) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71476759417100298116123696735152820825211245963868974902129692753452917816660394324542177706665065787372006783886593323583746108018069334671441065424923444379648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * (35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 : Int) = (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 1 * 71476759417100298116123696735152820825211245963868974902129692753452917816660394324542177706665065787372006783886593323583746108018069334671441065424923444379648 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2)))) = N3.frac (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617) (35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G003082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G003082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G003082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((632004817877 : Int) * 1099511627776 - (1264009635753 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1264009635753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1264009635753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1264009635753 : Int) = (1 : Int) * 1099511627776 * (1264009635753 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) / q11EdgeS003G003082P00LogDown) = N3.frac (1) (1264009635753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6211431925880302100183299102211493227338361474733867827675550227221017129855088359175317604878621733697358512117780823025172970466376363032 : Int) * 35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 - (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985) * (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) = (5755070950079146510122805848772150658981346683936647885538030518784216696277897409311107019652899673232749754362716754564362486594339054836020073658731134612157029 : Int) * 44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 * 35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) = N3.frac (5755070950079146510122805848772150658981346683936647885538030518784216696277897409311107019652899673232749754362716754564362486594339054836020073658731134612157029) (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((5755070950079146510122805848772150658981346683936647885538030518784216696277897409311107019652899673232749754362716754564362486594339054836020073658731134612157029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) * (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Int) = (6006077950168614367482170265955276816114024264443004077056756372602382780435405412810892734708496582613709807209555743279554658456174626085811960078225422401950740425246905733973 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogK : Rat) * L2.lo)) = N3.frac (6006077950168614367482170265955276816114024264443004077056756372602382780435405412810892734708496582613709807209555743279554658456174626085811960078225422401950740425246905733973) (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6211431925880302100183299102211493227338361474733867827675550227221017129855088359175317604878621733697358512117780823025172970466376363032 : Int) * 35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 + (64578560607789627518758678117630672467455372970870204737372649045188782543112314488410922715120013889598831924965916970075496209829122334746916617 : Int) * 44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985) * (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) = (5755070950079295686597809842811718991527798410790047707449593228957160027097191795398781609099367902464221681594801727866109157862539929232264778931324399989542299 : Int) * 44551044529874051243863617257394168046543847415842118371307363588914164386511446977976161305416107301222382982887930436556907916463683249985 * 35738379708550149058061848367576410412605622981934487451064846376726458908330197162271088853332532893686003391943296661791873054009034667335720532712461722189824 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) = N3.frac (5755070950079295686597809842811718991527798410790047707449593228957160027097191795398781609099367902464221681594801727866109157862539929232264778931324399989542299) (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1264009635753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5755070950079295686597809842811718991527798410790047707449593228957160027097191795398781609099367902464221681594801727866109157862539929232264778931324399989542299 : Int) * 1264009635753 + (1 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) * (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) = (5755070950111951947591251761973988407089145681777317515318360121450664182639099852860752308755909025890249687743986061644829685027661622645656995597844048841264539 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 * 1264009635753 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) / q11EdgeS003G003082P00LogDown)) = N3.frac (5755070950111951947591251761973988407089145681777317515318360121450664182639099852860752308755909025890249687743986061644829685027661622645656995597844048841264539) (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((5755070950111951947591251761973988407089145681777317515318360121450664182639099852860752308755909025890249687743986061644829685027661622645656995597844048841264539 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720) * (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Int) = (6006077950171742937805256200625590517021914762372555310141763905843150846114303483974059105975934718533504476230443829413977138683522151024240471573231390906918718371582296452267 : Int) * 41277828563375422162061434864550754026559494544134333005979897565119060039121377722423107625599075492207333917694507644369613377380435040772757215282893289129246720 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) / q11EdgeS003G003082P00LogDown)) + ((q11EdgeS003G003082P00LogK : Rat) * L2.hi)) = N3.frac (6006077950171742937805256200625590517021914762372555310141763905843150846114303483974059105975934718533504476230443829413977138683522151024240471573231390906918718371582296452267) (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1677543773036 : Int) * 3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 ≤ (6006077950168614367482170265955276816114024264443004077056756372602382780435405412810892734708496582613709807209555743279554658456174626085811960078225422401950740425246905733973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580270847575707812597991847276110082825753725424106411004434420800827985148840634476815625182131753060378785466556268876878240423960535083373155166723864939671770267881253634048 rfl
  have hInt114 : (6006077950168614367482170265955276816114024264443004077056756372602382780435405412810892734708496582613709807209555743279554658456174626085811960078225422401950740425246905733973 : Int) * 1099511627776 < ((1677543773036 : Int)+1) * 3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3356289646215435810950652682500535007902957836173177239010433129583603857571322493653439847535065235255902906818457658999557361514328634301846153236567197332328229732118746365951 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogK : Rat) * L2.lo))) = N3.frac (1677543773036) 1099511627776 := root129_rdn_cert (1677543773036 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1677543773038 : Int)-1) * 3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 < (6006077950171742937805256200625590517021914762372555310141763905843150846114303483974059105975934718533504476230443829413977138683522151024240471573231390906918718371582296452267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83609802332466449936358507288955412981076226311441815768891289500492901028420072910621203017506279587916823965699121458494334381958214980893572496163377198166792976279055368191 rfl
  have hInt118 : (6006077950171742937805256200625590517021914762372555310141763905843150846114303483974059105975934718533504476230443829413977138683522151024240471573231390906918718371582296452267 : Int) * 1099511627776 ≤ (1677543773038 : Int) * 3936560493791143623548644529776645090728711561597283650014867550384431842720163128130255472717196988316281692285013927876435601938289169385219308403291062272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3852950691458677173612286022487689677747635335285841834245976260883938941691743055219634269699690708728364868319314806417941267556330954404325735907127685073833207023720944631808 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) / q11EdgeS003G003082P00LogDown)) + ((q11EdgeS003G003082P00LogK : Rat) * L2.hi))) = N3.frac (1677543773038) 1099511627776 := root129_rup_cert (1677543773038 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G003082P00LogPositive.lo = N3.frac (419385943259) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G003082P00LogPositive.hi = N3.frac (838771886519) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1677543773036 : Int) * 274877906944 = (419385943259 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogK : Rat) * L2.lo))) = q11EdgeS003G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1677543773038 : Int) * 549755813888 = (838771886519 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G003082P00LogY * q11EdgeS003G003082P00LogP6) / ((1 : Rat) - (q11EdgeS003G003082P00LogY ^ 2))))) + ((q11EdgeS003G003082P00LogUp - q11EdgeS003G003082P00LogDown) / q11EdgeS003G003082P00LogDown)) + ((q11EdgeS003G003082P00LogK : Rat) * L2.hi))) = q11EdgeS003G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G003082P00LogValue : QI := ⟨((419385943259 : Rat) / 274877906944), ((838771886519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G003082P00LogValue_exact : logI q11EdgeS003G003082P00LogArgument = q11EdgeS003G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G003082P00LogArgument q11EdgeS003G003082P00LogK q11EdgeS003G003082P00LogPositive q11EdgeS003G003082P00LogValue q11EdgeS003G003082P00LogK_exact q11EdgeS003G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00LogArgument = N3.frac (457209973013351906437806383033420410850961) (99427185411370758423280913475174025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99427185411370758423280913475174025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99427185411370758423280913475174024999999 rfl
  have hInt7 : (0 : Int) * 99427185411370758423280913475174025000000 < (457209973013351906437806383033420410850961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457209973013351906437806383033420410850960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P00LogPositive.lo = N3.frac (419385943259) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G003082P00LogPositive.hi = N3.frac (838771886519) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G003082P00LogValue.lo = N3.frac (419385943259) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G003082P00LogValue.hi = N3.frac (838771886519) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (419385943259 : Int) * 274877906944 = (419385943259 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G003082P00LogPositive.lo = q11EdgeS003G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (838771886519 : Int) * 549755813888 = (838771886519 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G003082P00LogPositive.hi = q11EdgeS003G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G003082P00AtanMagnitude : Rat := ((74749569942725588191 : Rat) / 7554426612500000000)
def q11EdgeS003G003082P00AtanReduced : Rat := ((7554426612500000000 : Rat) / 74749569942725588191)
def q11EdgeS003G003082P00AtanRatio : Rat := ((7554426612500000000 : Rat) / 74749569942725588191)
def q11EdgeS003G003082P00AtanDown : Rat := ((111120102871 : Rat) / 1099511627776)
def q11EdgeS003G003082P00AtanUp : Rat := ((13890012859 : Rat) / 137438953472)
def q11EdgeS003G003082P00AtanIndex : Nat := 0
theorem q11EdgeS003G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G003082P00AtanArgument = q11EdgeS003G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G003082P00AtanArgument = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7554426612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554426612499999999 rfl
  have hInt5 : (0 : Int) * 7554426612500000000 ≤ (74749569942725588191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74749569942725588191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G003082P00AtanMagnitude = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hInt8 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74749569942725588191 : Int) * 7554426612500000000 = (74749569942725588191 : Int) * 7554426612500000000 := rfl
  have hBridge11 : q11EdgeS003G003082P00AtanArgument = q11EdgeS003G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G003082P00AtanMagnitude = q11EdgeS003G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G003082P00AtanMagnitude = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7554426612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554426612499999999 rfl
  have hInt5 : (1 : Int) * 7554426612500000000 < (74749569942725588191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67195143330225588190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7554426612500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7554426612500000000 * (74749569942725588191 : Int) = (7554426612500000000 : Int) * 1 * (74749569942725588191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G003082P00AtanMagnitude) = N3.frac (7554426612500000000) (74749569942725588191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G003082P00AtanReduced = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hInt14 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7554426612500000000 : Int) * 74749569942725588191 = (7554426612500000000 : Int) * 74749569942725588191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G003082P00AtanMagnitude) = q11EdgeS003G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G003082P00AtanIndex_exact : atIdx q11EdgeS003G003082P00AtanReduced = q11EdgeS003G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G003082P00AtanReduced = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (74749569942725588191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74749569942725588190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7554426612500000000 : Int) * 8 < (1 : Int) * 74749569942725588191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14314157042725588190 rfl
  have hBridge13 : q11EdgeS003G003082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G003082P00AtanIndex]
theorem q11EdgeS003G003082P00AtanRatio_exact : (q11EdgeS003G003082P00AtanReduced - (q11EdgeS003G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G003082P00AtanReduced * ((q11EdgeS003G003082P00AtanIndex : Rat) / 4)) = q11EdgeS003G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G003082P00AtanReduced = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G003082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G003082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G003082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7554426612500000000 : Int) * 1 - (0 : Int) * 74749569942725588191) * (74749569942725588191 : Int) = (7554426612500000000 : Int) * 74749569942725588191 * 1 := rfl
  have hBridge16 : (q11EdgeS003G003082P00AtanReduced - ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (7554426612500000000) (74749569942725588191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7554426612500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 74749569942725588191 * 1 := rfl
  have hBridge22 : (q11EdgeS003G003082P00AtanReduced * ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G003082P00AtanReduced * ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7554426612500000000 : Int) * 1 * (74749569942725588191 : Int) = (7554426612500000000 : Int) * 74749569942725588191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P00AtanReduced - ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P00AtanReduced * ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7554426612500000000) (74749569942725588191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G003082P00AtanRatio = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hInt35 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74749569942725588191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7554426612500000000 : Int) * 74749569942725588191 = (7554426612500000000 : Int) * 74749569942725588191 := rfl
  have hBridge38 : ((q11EdgeS003G003082P00AtanReduced - ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G003082P00AtanReduced * ((q11EdgeS003G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G003082P00AtanDown_exact : rdn q11EdgeS003G003082P00AtanRatio = q11EdgeS003G003082P00AtanDown := by
  have hBridge1 : q11EdgeS003G003082P00AtanRatio = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hInt2 : 0 < (74749569942725588191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111120102871 : Int) * 74749569942725588191 ≤ (7554426612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25531650892097203639 rfl
  have hInt4 : (7554426612500000000 : Int) * 1099511627776 < ((111120102871 : Int)+1) * 74749569942725588191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49217919050628384551 rfl
  have hBridge5 : (rdn q11EdgeS003G003082P00AtanRatio) = N3.frac (111120102871) 1099511627776 := root129_rdn_cert (111120102871 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111120102871 : Int) * 1099511627776 = (111120102871 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G003082P00AtanRatio) = q11EdgeS003G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G003082P00AtanUp_exact : rup q11EdgeS003G003082P00AtanRatio = q11EdgeS003G003082P00AtanUp := by
  have hBridge1 : q11EdgeS003G003082P00AtanRatio = N3.frac (7554426612500000000) (74749569942725588191) := rfl
  have hInt2 : 0 < (74749569942725588191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111120102872 : Int)-1) * 74749569942725588191 < (7554426612500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25531650892097203638 rfl
  have hInt4 : (7554426612500000000 : Int) * 1099511627776 ≤ (111120102872 : Int) * 74749569942725588191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49217919050628384552 rfl
  have hBridge5 : (rup q11EdgeS003G003082P00AtanRatio) = N3.frac (111120102872) 1099511627776 := root129_rup_cert (111120102872 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G003082P00AtanUp = N3.frac (13890012859) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111120102872 : Int) * 137438953472 = (13890012859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G003082P00AtanRatio) = q11EdgeS003G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G003082P00AtanH0 : Rat := ((8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G003082P00AtanH1 : Rat := ((2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G003082P00AtanH2 : Rat := ((1215562541189466307030687570865147074721470260049738773465231825656898314293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G003082P00AtanH3 : Rat := ((143548855608399917942932189900143172677276119499295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G003082P00AtanH4 : Rat := ((13187054920402366319784167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G003082P00AtanP1 : Rat := ((12347677262061622442641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G003082P00AtanP2 : Rat := ((152465133768033604711658147183321043335054881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G003082P00AtanP3 : Rat := ((1882590265484732197310410413298247213953178338350618516749009580721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G003082P00AtanP4 : Rat := ((23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G003082P00AtanP5 : Rat := ((287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G003082P00AtanP6 : Rat := ((3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G003082P00AtanH6_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 6 0 = q11EdgeS003G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G003082P00AtanH5_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 5 1 = q11EdgeS003G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12347677262061622442641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH6)) = q11EdgeS003G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 5 0 q11EdgeS003G003082P00AtanH6 q11EdgeS003G003082P00AtanH5 q11EdgeS003G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6eec8b525c5ba93 : q11EdgeS003G003082P00AtanH4 = N3.frac (13187054920402366319784167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanH4_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 4 2 = q11EdgeS003G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH4 = N3.frac (13187054920402366319784167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6eec8b525c5ba93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12347677262061622442641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12347677262061622442641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH5) = N3.frac (-12347677262061622442641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12347677262061622442641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187054920402366319784167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH5)) = N3.frac (13187054920402366319784167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187054920402366319784167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187054920402366319784167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH5)) = q11EdgeS003G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 4 1 q11EdgeS003G003082P00AtanH5 q11EdgeS003G003082P00AtanH4 q11EdgeS003G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95302f1db0b29349 : q11EdgeS003G003082P00AtanH3 = N3.frac (143548855608399917942932189900143172677276119499295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanH3_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 3 3 = q11EdgeS003G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH3 = N3.frac (143548855608399917942932189900143172677276119499295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95302f1db0b29349
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH4 = N3.frac (13187054920402366319784167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6eec8b525c5ba93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12347677262061622442641 : Int) * (13187054920402366319784167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-162829498194210137033229791252692324094457465047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH4) = N3.frac (-162829498194210137033229791252692324094457465047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-162829498194210137033229791252692324094457465047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143548855608399917942932189900143172677276119499295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH4)) = N3.frac (143548855608399917942932189900143172677276119499295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143548855608399917942932189900143172677276119499295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143548855608399917942932189900143172677276119499295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH4)) = q11EdgeS003G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 3 2 q11EdgeS003G003082P00AtanH4 q11EdgeS003G003082P00AtanH3 q11EdgeS003G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b1791a6544a67af8 : q11EdgeS003G003082P00AtanH2 = N3.frac (1215562541189466307030687570865147074721470260049738773465231825656898314293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanH2_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 2 4 = q11EdgeS003G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH2 = N3.frac (1215562541189466307030687570865147074721470260049738773465231825656898314293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1791a6544a67af8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH3 = N3.frac (143548855608399917942932189900143172677276119499295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95302f1db0b29349
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12347677262061622442641 : Int) * (143548855608399917942932189900143172677276119499295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1772494940390806674107519429939091349395216097013032902608254367777438095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH3) = N3.frac (-1772494940390806674107519429939091349395216097013032902608254367777438095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1772494940390806674107519429939091349395216097013032902608254367777438095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215562541189466307030687570865147074721470260049738773465231825656898314293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH3)) = N3.frac (1215562541189466307030687570865147074721470260049738773465231825656898314293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215562541189466307030687570865147074721470260049738773465231825656898314293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215562541189466307030687570865147074721470260049738773465231825656898314293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH3)) = q11EdgeS003G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 2 3 q11EdgeS003G003082P00AtanH3 q11EdgeS003G003082P00AtanH2 q11EdgeS003G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4aad63c06af03ead : q11EdgeS003G003082P00AtanH1 = N3.frac (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanH1_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 1 5 = q11EdgeS003G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH1 = N3.frac (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aad63c06af03ead
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH2 = N3.frac (1215562541189466307030687570865147074721470260049738773465231825656898314293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b1791a6544a67af8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12347677262061622442641 : Int) * (1215562541189466307030687570865147074721470260049738773465231825656898314293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15009373950459017486208927742415990842686542461583439184307514342597326469826115634284489982967813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH2) = N3.frac (-15009373950459017486208927742415990842686542461583439184307514342597326469826115634284489982967813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15009373950459017486208927742415990842686542461583439184307514342597326469826115634284489982967813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH2)) = N3.frac (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH2)) = q11EdgeS003G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 1 4 q11EdgeS003G003082P00AtanH2 q11EdgeS003G003082P00AtanH1 q11EdgeS003G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bbc8f004e86a746d : q11EdgeS003G003082P00AtanH0 = N3.frac (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanH0_exact : hsum (-q11EdgeS003G003082P00AtanDown ^ 2) 0 6 = q11EdgeS003G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge8 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (-12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G003082P00AtanH0 = N3.frac (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbc8f004e86a746d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G003082P00AtanH1 = N3.frac (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4aad63c06af03ead
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12347677262061622442641 : Int) * (2452055652538192127680041142883416701523437180860350510104525542692066456806813719642236720428777467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30277191826155509180343319401655858605999839469234461015962484979137110472675460154656427110116492007079421646385960770347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH1) = N3.frac (-30277191826155509180343319401655858605999839469234461015962484979137110472675460154656427110116492007079421646385960770347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30277191826155509180343319401655858605999839469234461015962484979137110472675460154656427110116492007079421646385960770347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH1)) = N3.frac (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G003082P00AtanDown ^ 2)) * q11EdgeS003G003082P00AtanH1)) = q11EdgeS003G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G003082P00AtanDown ^ 2) 0 5 q11EdgeS003G003082P00AtanH1 q11EdgeS003G003082P00AtanH0 q11EdgeS003G003082P00AtanH1_exact hBridge33
theorem q11EdgeS003G003082P00AtanP0_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_acd4a8fadb76c71a : q11EdgeS003G003082P00AtanP1 = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP1_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP1 = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acd4a8fadb76c71a
  have hBridge2 : q11EdgeS003G003082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP0 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12347677262061622442641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12347677262061622442641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP0 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 0 q11EdgeS003G003082P00AtanP0 q11EdgeS003G003082P00AtanP1 q11EdgeS003G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6347ac6e75183bde : q11EdgeS003G003082P00AtanP2 = N3.frac (152465133768033604711658147183321043335054881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP2_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP2 = N3.frac (152465133768033604711658147183321043335054881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6347ac6e75183bde
  have hBridge2 : q11EdgeS003G003082P00AtanP1 = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_acd4a8fadb76c71a
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12347677262061622442641 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (152465133768033604711658147183321043335054881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP1 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (152465133768033604711658147183321043335054881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (152465133768033604711658147183321043335054881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (152465133768033604711658147183321043335054881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP1 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 1 q11EdgeS003G003082P00AtanP1 q11EdgeS003G003082P00AtanP2 q11EdgeS003G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f775cb7045f953d : q11EdgeS003G003082P00AtanP3 = N3.frac (1882590265484732197310410413298247213953178338350618516749009580721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP3_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP3 = N3.frac (1882590265484732197310410413298247213953178338350618516749009580721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f775cb7045f953d
  have hBridge2 : q11EdgeS003G003082P00AtanP2 = N3.frac (152465133768033604711658147183321043335054881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6347ac6e75183bde
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (152465133768033604711658147183321043335054881 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1882590265484732197310410413298247213953178338350618516749009580721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP2 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (1882590265484732197310410413298247213953178338350618516749009580721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1882590265484732197310410413298247213953178338350618516749009580721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1882590265484732197310410413298247213953178338350618516749009580721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP2 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 2 q11EdgeS003G003082P00AtanP2 q11EdgeS003G003082P00AtanP3 q11EdgeS003G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_117dcbb967c876f8 : q11EdgeS003G003082P00AtanP4 = N3.frac (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP4_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP4 = N3.frac (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_117dcbb967c876f8
  have hBridge2 : q11EdgeS003G003082P00AtanP3 = N3.frac (1882590265484732197310410413298247213953178338350618516749009580721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f775cb7045f953d
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1882590265484732197310410413298247213953178338350618516749009580721 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP3 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP3 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 3 q11EdgeS003G003082P00AtanP3 q11EdgeS003G003082P00AtanP4 q11EdgeS003G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bcba2b8ed0355029 : q11EdgeS003G003082P00AtanP5 = N3.frac (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP5_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP5 = N3.frac (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcba2b8ed0355029
  have hBridge2 : q11EdgeS003G003082P00AtanP4 = N3.frac (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_117dcbb967c876f8
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23245617014904380971540390088060796208350149643650542629912566440984083606583539281924161 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP4 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP4 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 4 q11EdgeS003G003082P00AtanP4 q11EdgeS003G003082P00AtanP5 q11EdgeS003G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2380bcd6d71e2d7b : q11EdgeS003G003082P00AtanP6 = N3.frac (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanP6_exact : (q11EdgeS003G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G003082P00AtanP6 = N3.frac (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2380bcd6d71e2d7b
  have hBridge2 : q11EdgeS003G003082P00AtanP5 = N3.frac (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bcba2b8ed0355029
  have hBridge3 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111120102871 : Int) * (111120102871 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12347677262061622442641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G003082P00AtanDown ^ 2) = (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanDown) := pow_two q11EdgeS003G003082P00AtanDown
  have hBridge10 : (q11EdgeS003G003082P00AtanDown ^ 2) = N3.frac (12347677262061622442641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (287029376657527591727630342663476830557077248642471055286992699844463746469273164698539412947502323939334549201 : Int) * (12347677262061622442641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G003082P00AtanP5 * (q11EdgeS003G003082P00AtanDown ^ 2)) = N3.frac (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G003082P00AtanP5 * (q11EdgeS003G003082P00AtanDown ^ 2)) = q11EdgeS003G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G003082P00AtanDown ^ 2) 5 q11EdgeS003G003082P00AtanP5 q11EdgeS003G003082P00AtanP6 q11EdgeS003G003082P00AtanP5_exact hBridge19
def q11EdgeS003G003082P00AtanSeries : QI := ⟨((15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Rat) / (45045 * 2 ^ 520)), ((15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G003082P00AtanShifted : QI := ⟨((15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Rat) / (45045 * 2 ^ 520)), ((15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G003082P00AtanPositive : QI := ⟨((4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G003082P00AtanValue : QI := ⟨((808182369825 : Rat) / 549755813888), ((404091184913 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0eeb55afe53b11da : q11EdgeS003G003082P00AtanSeries.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40970695aad90997 : q11EdgeS003G003082P00AtanSeries.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanSeries_exact : atser q11EdgeS003G003082P00AtanRatio = q11EdgeS003G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G003082P00AtanRatio q11EdgeS003G003082P00AtanDown q11EdgeS003G003082P00AtanUp q11EdgeS003G003082P00AtanH0 q11EdgeS003G003082P00AtanP6 q11EdgeS003G003082P00AtanSeries
    q11EdgeS003G003082P00AtanDown_exact q11EdgeS003G003082P00AtanUp_exact q11EdgeS003G003082P00AtanH0_exact q11EdgeS003G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00AtanDown = N3.frac (111120102871) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G003082P00AtanUp = N3.frac (13890012859) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G003082P00AtanH0 = N3.frac (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bbc8f004e86a746d
  have hBridge7 : q11EdgeS003G003082P00AtanP6 = N3.frac (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2380bcd6d71e2d7b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111120102871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111120102871 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (111120102871 : Int) * (8917218635744982753977416611588780285946430732684025010942272185434206899815679279237064722005561093918325069239184103777493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (990882252127180761344091418290569516123784178611124761154242185887931058509816272447565766305342966190279574165876335315862961854482403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) = N3.frac (990882252127180761344091418290569516123784178611124761154242185887931058509816272447565766305342966190279574165876335315862961854482403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111120102871 : Int) * (3544146107697874456812240957569192145419080812396796185691421411950401386301528234253142945723299136028714755281373812083848214879841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) = N3.frac (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat)) = N3.frac (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((990882252127180761344091418290569516123784178611124761154242185887931058509816272447565766305342966190279574165876335315862961854482403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) - ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat))) = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((990882252127180761344091418290569516123784178611124761154242185887931058509816272447565766305342966190279574165876335315862961854482403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (393825880077242054629019461937128177299333451279794244224851165558140670795566827614720229983840969497016206016781848548962636514997644824123511 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15572740804329105860697847560833730385624047920858924698412410984305058380241825682622499605494972725273251943321083305855080796034739815845519524391004724437679 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) + ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat))) = N3.frac (15572740804329105860697847560833730385624047920858924698412410984305058380241825682622499605494972725273251943321083305855080796034739815845519524391004724437679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13890012859 : Int) * 1099511627776 - (111120102871 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G003082P00AtanUp - q11EdgeS003G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15572740804329105860697847560833730385624047920858924698412410984305058380241825682622499605494972725273251943321083305855080796034739815845519524391004724437679 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) + ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P00AtanUp - q11EdgeS003G003082P00AtanDown)) = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G003082P00AtanSeries.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eeb55afe53b11da
  have hBridge52 : q11EdgeS003G003082P00AtanSeries.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40970695aad90997
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) - ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat))) = q11EdgeS003G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanH0) + ((q11EdgeS003G003082P00AtanDown * q11EdgeS003G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G003082P00AtanUp - q11EdgeS003G003082P00AtanDown)) = q11EdgeS003G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e5d161aab08573db : q11EdgeS003G003082P00AtanShifted.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7565f6343a52497 : q11EdgeS003G003082P00AtanShifted.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanShifted_exact : atanS q11EdgeS003G003082P00AtanReduced = q11EdgeS003G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G003082P00AtanReduced q11EdgeS003G003082P00AtanRatio q11EdgeS003G003082P00AtanIndex q11EdgeS003G003082P00AtanSeries q11EdgeS003G003082P00AtanShifted
    q11EdgeS003G003082P00AtanIndex_exact q11EdgeS003G003082P00AtanRatio_exact q11EdgeS003G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00AtanSeries.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0eeb55afe53b11da
  have hBridge5 : q11EdgeS003G003082P00AtanSeries.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40970695aad90997
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G003082P00AtanSeries.lo) = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G003082P00AtanSeries.hi) = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G003082P00AtanShifted.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d161aab08573db
  have hBridge17 : q11EdgeS003G003082P00AtanShifted.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7565f6343a52497
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G003082P00AtanSeries.lo) = q11EdgeS003G003082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G003082P00AtanSeries.hi) = q11EdgeS003G003082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G003082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6cf2f328d1bb2c37 : q11EdgeS003G003082P00AtanPositive.lo = N3.frac (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7ee991bb1a382ae : q11EdgeS003G003082P00AtanPositive.hi = N3.frac (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G003082P00AtanPositive_exact : atanP q11EdgeS003G003082P00AtanMagnitude = q11EdgeS003G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G003082P00AtanMagnitude q11EdgeS003G003082P00AtanReduced q11EdgeS003G003082P00AtanShifted q11EdgeS003G003082P00AtanPositive
    q11EdgeS003G003082P00AtanReduced_exact q11EdgeS003G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00AtanMagnitude = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7554426612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554426612499999999 rfl
  have hInt7 : (1 : Int) * 7554426612500000000 < (74749569942725588191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67195143330225588190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G003082P00AtanShifted.lo = N3.frac (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5d161aab08573db
  have hBridge24 : q11EdgeS003G003082P00AtanShifted.hi = N3.frac (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7565f6343a52497
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15572740804469725024146831430896314432840081097101370301748754609795509105488150552597635947853291913685746939161977709967444557363065269909993065202626565415599 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P00AtanShifted.hi) = N3.frac (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15572740804326376647348912273395151280752823622590240317595042010192580161664507767773886327379602714079463925402468983547384497824295504774470590712373548506449 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P00AtanShifted.lo) = N3.frac (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G003082P00AtanPositive.lo = N3.frac (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cf2f328d1bb2c37
  have hBridge46 : q11EdgeS003G003082P00AtanPositive.hi = N3.frac (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ee991bb1a382ae
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G003082P00AtanShifted.hi) = q11EdgeS003G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G003082P00AtanShifted.lo) = q11EdgeS003G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G003082P00AtanValue_exact : atanI q11EdgeS003G003082P00AtanArgument = q11EdgeS003G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G003082P00AtanArgument q11EdgeS003G003082P00AtanMagnitude q11EdgeS003G003082P00AtanPositive q11EdgeS003G003082P00AtanValue
    q11EdgeS003G003082P00AtanMagnitude_exact q11EdgeS003G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00AtanArgument = N3.frac (74749569942725588191) (7554426612500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7554426612500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7554426612499999999 rfl
  have hInt7 : (0 : Int) * 7554426612500000000 ≤ (74749569942725588191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74749569942725588191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G003082P00AtanPositive.lo = N3.frac (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cf2f328d1bb2c37
  have hBridge10 : q11EdgeS003G003082P00AtanPositive.hi = N3.frac (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ee991bb1a382ae
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1616364739650 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2822893963122969754317228458830943430948575208100808118880381037324967010667708323484309845318264518670390189821522063815680480461983765348853696606019139520112748749737951232 rfl
  have hInt13 : (4335248136866611771856050950783339807336660162466306074559948688505843218711388142552558516584401681538375653377786070886145792788238051353950488717267129350402630461321780557 : Int) * 1099511627776 < ((1616364739650 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 126103635530664456377654139041040645283397611179388949965116156192839926513262983010028180858142536506843623908996804156523345960204385252889973899249698879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G003082P00AtanPositive.lo) = N3.frac (1616364739650) 1099511627776 := root129_rdn_cert (1616364739650 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1616364739652 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2880129731666718863557001413315977792873459300722718442372487026825443989737716563454128031950708828654949915209276129220933456640701206526520233630638794425878453218101428223 rfl
  have hInt17 : (4335248136869345925175809960793155432310255910952780748362009137769231221569341725337617140894209606605818256704459517112121608378244744302506013054346580100000055784062968499 : Int) * 1099511627776 ≤ (1616364739652 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68867866986915347137881184556006283358513518557478626473010166692362947443254743040209994225698226522283898521242738751270369781486944075223436874630043974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G003082P00AtanPositive.hi) = N3.frac (1616364739652) 1099511627776 := root129_rup_cert (1616364739652 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G003082P00AtanValue.lo = N3.frac (808182369825) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G003082P00AtanValue.hi = N3.frac (404091184913) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616364739650 : Int) * 549755813888 = (808182369825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G003082P00AtanPositive.lo) = q11EdgeS003G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616364739652 : Int) * 274877906944 = (404091184913 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G003082P00AtanPositive.hi) = q11EdgeS003G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G003082P00 : EV := ⟨⟨((-207773415441 : Rat) / 1099511627776), ((-103886707719 : Rat) / 549755813888)⟩, ⟨((419385943259 : Rat) / 549755813888), ((838771886519 : Rat) / 1099511627776)⟩, ⟨((808182369825 : Rat) / 549755813888), ((404091184913 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G003082P00AtU_exact : edge q11EdgeS003G003082P00U q11EdgeS003G003082Y = q11EdgeS003G003082P00 := by
  refine q11Edge082_exact q11EdgeS003G003082P00U q11EdgeS003G003082Y q11EdgeS003G003082P00LogArgument q11EdgeS003G003082P00AtanArgument q11EdgeS003G003082P00LogValue q11EdgeS003G003082P00AtanValue q11EdgeS003G003082P00
    q11EdgeS003G003082P00LogArgument_exact q11EdgeS003G003082P00AtanArgument_exact q11EdgeS003G003082P00LogValue_exact q11EdgeS003G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G003082P00U = N3.frac (672746129484530293719) (315320765905721405000) := rfl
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
  have hInt18 : (0 : Int) * 315320765905721405000 ≤ (672746129484530293719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672746129484530293719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63064153181144281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63064153181144280 rfl
  have hInt22 : (0 : Int) * 63064153181144281 ≤ (13597967902500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13597967902500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G003082P00LogValue.lo = N3.frac (419385943259) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G003082P00LogValue.hi = N3.frac (838771886519) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (419385943259 : Int) * (549755813888 : Int) = (419385943259 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) = N3.frac (419385943259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (838771886519 : Int) * (1099511627776 : Int) = (838771886519 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) = N3.frac (838771886519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G003082P00AtanValue.lo = N3.frac (808182369825) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G003082P00AtanValue.hi = N3.frac (404091184913) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((419385943259 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130369870629 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-130369870629) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (672746129484530293719 : Int) * (-130369870629 : Int) * (173349424296287392481557872640000 : Int) = (-87705825867058696848977401279251 : Int) * 315320765905721405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-87705825867058696848977401279251) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13597967902500000 : Int) * (808182369825 : Int) * (1083433901851796203009736704 : Int) = (343426185132710454439453125 : Int) * 63064153181144281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.lo) = N3.frac (343426185132710454439453125) (1083433901851796203009736704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083433901851796203009736704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (173349424296287392481557872640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-87705825867058696848977401279251 : Int) * 1083433901851796203009736704 + (343426185132710454439453125 : Int) * 173349424296287392481557872640000) * (173349424296287392481557872640000 : Int) = (-32757636245825024138664901279251 : Int) * 173349424296287392481557872640000 * 1083433901851796203009736704 := rfl
  have hBridge57 : ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.lo)) = N3.frac (-32757636245825024138664901279251) (173349424296287392481557872640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((838771886519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-260739741257 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-260739741257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (315320765905721405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (672746129484530293719 : Int) * (-260739741257 : Int) * (346698848592574784963115745280000 : Int) = (-175411651733444647568470272264783 : Int) * 315320765905721405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-175411651733444647568470272264783) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63064153181144281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13597967902500000 : Int) * (404091184913 : Int) * (541716950925898101504868352 : Int) = (171713092566567695468203125 : Int) * 63064153181144281 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.hi) = N3.frac (171713092566567695468203125) (541716950925898101504868352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (541716950925898101504868352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346698848592574784963115745280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-175411651733444647568470272264783 : Int) * 541716950925898101504868352 + (171713092566567695468203125 : Int) * 346698848592574784963115745280000) * (346698848592574784963115745280000 : Int) = (-65515272490841322468820272264783 : Int) * 346698848592574784963115745280000 * 541716950925898101504868352 := rfl
  have hBridge77 : ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.hi)) = N3.frac (-65515272490841322468820272264783) (346698848592574784963115745280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (173349424296287392481557872640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-207773415441 : Int) * 173349424296287392481557872640000 ≤ (-32757636245825024138664901279251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29529497223405857967275690164224 rfl
  have hInt80 : (-32757636245825024138664901279251 : Int) * 1099511627776 < ((-207773415441 : Int)+1) * 173349424296287392481557872640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143819927072881534514282182475775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.lo))) = N3.frac (-207773415441) 1099511627776 := root129_rdn_cert (-207773415441 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346698848592574784963115745280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-207773415438 : Int)-1) * 346698848592574784963115745280000 < (-65515272490841322468820272264783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254864727400437471664480968507391 rfl
  have hInt84 : (-65515272490841322468820272264783 : Int) * 1099511627776 ≤ (-207773415438 : Int) * 346698848592574784963115745280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91834121192137313298634776772608 rfl
  have hBridge85 : (rup ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.hi))) = N3.frac (-207773415438) 1099511627776 := root129_rup_cert (-207773415438 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G003082P00.g.lo = N3.frac (-207773415441) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-207773415441 : Int) * 1099511627776 = (-207773415441 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.lo))) = q11EdgeS003G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G003082P00.g.hi = N3.frac (-103886707719) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-207773415438 : Int) * 549755813888 = (-103886707719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G003082Y * q11EdgeS003G003082P00AtanValue.hi))) = q11EdgeS003G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G003082P00.l.lo = N3.frac (419385943259) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (419385943259 : Int) * 549755813888 = (419385943259 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.lo) = q11EdgeS003G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G003082P00.l.hi = N3.frac (838771886519) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (838771886519 : Int) * 1099511627776 = (838771886519 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G003082P00LogValue.hi) = q11EdgeS003G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G003082P00.a.lo = N3.frac (808182369825) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (808182369825 : Int) * 549755813888 = (808182369825 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G003082P00AtanValue.lo = q11EdgeS003G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G003082P00.a.hi = N3.frac (404091184913) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (404091184913 : Int) * 274877906944 = (404091184913 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G003082P00AtanValue.hi = q11EdgeS003G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G003082P00_exact : edge (q11EdgeS003G003082X - pinnedEdge 0) q11EdgeS003G003082Y = q11EdgeS003G003082P00 := by
  rw [q11EdgeS003G003082P00U_exact]
  exact q11EdgeS003G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
