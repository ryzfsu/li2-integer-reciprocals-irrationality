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
def q11EdgeS001G032082P07U : Rat := ((798405493956188906363 : Rat) / 626936563710642325625)
def q11EdgeS001G032082P07LogArgument : Rat := ((643798541376288137667349991069669981887769 : Rat) / 393049454917308283804341168719708531640625)
def q11EdgeS001G032082P07AtanArgument : Rat := ((798405493956188906363 : Rat) / 79669370506250000000)
theorem q11EdgeS001G032082P07U_exact : q11EdgeS001G032082X - pinnedEdge 7 = q11EdgeS001G032082P07U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029673025045292181529 : Int) * 32 - (36 : Int) * 5015492509685138605000) * (626936563710642325625 : Int) = (798405493956188906363 : Int) * 5015492509685138605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G032082X - pinnedEdge 7) = N3.frac (798405493956188906363) (626936563710642325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G032082P07U = N3.frac (798405493956188906363) (626936563710642325625) := rfl
  have hInt9 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798405493956188906363 : Int) * 626936563710642325625 = (798405493956188906363 : Int) * 626936563710642325625 := rfl
  have hBridge12 : (q11EdgeS001G032082X - pinnedEdge 7) = q11EdgeS001G032082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G032082P07LogArgument_exact : q11EdgeS001G032082P07U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082P07LogArgument := by
  have hBridge1 : q11EdgeS001G032082P07U = N3.frac (798405493956188906363) (626936563710642325625) := rfl
  have hInt2 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798405493956188906363 : Int) * (798405493956188906363 : Int) * (393049454917308283804341168719708531640625 : Int) = (637451332779426000286060928569669981887769 : Int) * 626936563710642325625 * 626936563710642325625 := rfl
  have hBridge6 : (q11EdgeS001G032082P07U * q11EdgeS001G032082P07U) = N3.frac (637451332779426000286060928569669981887769) (393049454917308283804341168719708531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07U ^ 2) = (q11EdgeS001G032082P07U * q11EdgeS001G032082P07U) := pow_two q11EdgeS001G032082P07U
  have hBridge8 : (q11EdgeS001G032082P07U ^ 2) = N3.frac (637451332779426000286060928569669981887769) (393049454917308283804341168719708531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((637451332779426000286060928569669981887769 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 393049454917308283804341168719708531640625) * (393049454917308283804341168719708531640625 : Int) = (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082P07U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082P07LogArgument = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := rfl
  have hInt23 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 = (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 := rfl
  have hBridge26 : ((q11EdgeS001G032082P07U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082P07AtanArgument_exact : q11EdgeS001G032082P07U / q11EdgeS001G032082Y = q11EdgeS001G032082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G032082P07U = N3.frac (798405493956188906363) (626936563710642325625) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798405493956188906363 : Int) * 1003098501937027721 * (79669370506250000000 : Int) = (798405493956188906363 : Int) * 626936563710642325625 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082P07U / q11EdgeS001G032082Y) = N3.frac (798405493956188906363) (79669370506250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082P07AtanArgument = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hInt10 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798405493956188906363 : Int) * 79669370506250000000 = (798405493956188906363 : Int) * 79669370506250000000 := rfl
  have hBridge13 : (q11EdgeS001G032082P07U / q11EdgeS001G032082Y) = q11EdgeS001G032082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082P07LogK : Int := 1
def q11EdgeS001G032082P07LogDown : Rat := ((900476992567 : Rat) / 1099511627776)
def q11EdgeS001G032082P07LogUp : Rat := ((112559624071 : Rat) / 137438953472)
def q11EdgeS001G032082P07LogY : Rat := ((-199034635209 : Rat) / 1999988620343)
theorem q11EdgeS001G032082P07LogK_exact : logRed q11EdgeS001G032082P07LogArgument = q11EdgeS001G032082P07LogK := by
  have hBridge1 : q11EdgeS001G032082P07LogArgument = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := rfl
  have hInt2 : (393049454917308283804341168719708531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-102698517512048208802115432421935697113046 : Int) * 643798541376288137667349991069669981887769 + (168215869399116402734178496777105585577623 : Int) * 393049454917308283804341168719708531640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082P07LogArgument.num = (643798541376288137667349991069669981887769 : Int) ∧ q11EdgeS001G032082P07LogArgument.den = (393049454917308283804341168719708531640625 : Nat) := N3.canonical hInt2 (-102698517512048208802115432421935697113046) (168215869399116402734178496777105585577623) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 643798541376288137667349991069669981887769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643798541376288137667349991069669981887769 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643798541376288137667349991069669981887769 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393049454917308283804341168719708531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393049454917308283804341168719708531640625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393049454917308283804341168719708531640625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643798541376288137667349991069669981887769 : Int) * 1 * (393049454917308283804341168719708531640625 : Int) = (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082P07LogArgument / pow2z (0 : Int)) = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (393049454917308283804341168719708531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393049454917308283804341168719708531640624 rfl
  have hInt41 : (4 : Int) * 393049454917308283804341168719708531640625 < (643798541376288137667349991069669981887769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359197804459631277784685298330175819100806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G032082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643798541376288137667349991069669981887769 : Int) - (Nat.log2 393049454917308283804341168719708531640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G032082P07LogDown_exact : rdn (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK) = q11EdgeS001G032082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogArgument = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := rfl
  have hInt10 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786098909834616567608682337439417063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643798541376288137667349991069669981887769 : Int) * 1 * (786098909834616567608682337439417063281250 : Int) = (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK) = N3.frac (643798541376288137667349991069669981887769) (786098909834616567608682337439417063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786098909834616567608682337439417063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900476992567 : Int) * 786098909834616567608682337439417063281250 ≤ (643798541376288137667349991069669981887769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384231425569070154213760503422205654602994 rfl
  have hInt18 : (643798541376288137667349991069669981887769 : Int) * 1099511627776 < ((900476992567 : Int)+1) * 786098909834616567608682337439417063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401867484265546413394921834017211408678255 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK)) = N3.frac (900476992567) 1099511627776 := root129_rdn_cert (900476992567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P07LogDown = N3.frac (900476992567) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900476992567 : Int) * 1099511627776 = (900476992567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK)) = q11EdgeS001G032082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P07LogUp_exact : rup (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK) = q11EdgeS001G032082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G032082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G032082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogArgument = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := rfl
  have hInt10 : (393049454917308283804341168719708531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (786098909834616567608682337439417063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643798541376288137667349991069669981887769 : Int) * 1 * (786098909834616567608682337439417063281250 : Int) = (643798541376288137667349991069669981887769 : Int) * 393049454917308283804341168719708531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK) = N3.frac (643798541376288137667349991069669981887769) (786098909834616567608682337439417063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (786098909834616567608682337439417063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900476992568 : Int)-1) * 786098909834616567608682337439417063281250 < (643798541376288137667349991069669981887769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384231425569070154213760503422205654602993 rfl
  have hInt18 : (643798541376288137667349991069669981887769 : Int) * 1099511627776 ≤ (900476992568 : Int) * 786098909834616567608682337439417063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401867484265546413394921834017211408678256 rfl
  have hBridge19 : (rup (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK)) = N3.frac (900476992568) 1099511627776 := root129_rup_cert (900476992568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082P07LogUp = N3.frac (112559624071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900476992568 : Int) * 137438953472 = (112559624071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082P07LogArgument / pow2z q11EdgeS001G032082P07LogK)) = q11EdgeS001G032082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082P07LogY_exact : logCoordinate q11EdgeS001G032082P07LogDown = q11EdgeS001G032082P07LogY := by
  have hBridge1 : q11EdgeS001G032082P07LogDown = N3.frac (900476992567) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900476992567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199034635209 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082P07LogDown - (1 : Rat)) = N3.frac (-199034635209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900476992567 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999988620343 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082P07LogDown + (1 : Rat)) = N3.frac (1999988620343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199034635209 : Int) * 1099511627776 * (1999988620343 : Int) = (-199034635209 : Int) * 1099511627776 * (1999988620343 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082P07LogDown - (1 : Rat)) / (q11EdgeS001G032082P07LogDown + (1 : Rat))) = N3.frac (-199034635209) (1999988620343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082P07LogDown = ((q11EdgeS001G032082P07LogDown - (1 : Rat)) / (q11EdgeS001G032082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082P07LogDown = N3.frac (-199034635209) (1999988620343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt23 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199034635209 : Int) * 1999988620343 = (-199034635209 : Int) * 1999988620343 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082P07LogDown = q11EdgeS001G032082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082P07LogH0 : Rat := ((56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684 : Rat) / 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695)
def q11EdgeS001G032082P07LogH1 : Rat := ((14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207 : Rat) / 42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165)
def q11EdgeS001G032082P07LogH2 : Rat := ((708994669528038229622175009560820645707166040130481295686017231455791752864 : Rat) / 3519879832531422065516324885212746418354056195455008769449194425437942874695)
def q11EdgeS001G032082P07LogH3 : Rat := ((25337524328086923944241463889206915364654347916785 : Rat) / 175995994394922970988563992021938950754563757119211)
def q11EdgeS001G032082P07LogH4 : Rat := ((44356032370631479850077268 : Rat) / 395995493668648162750327251)
def q11EdgeS001G032082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P07LogP1 : Rat := ((39614786012779702473681 : Rat) / 3999954481501496593437649)
def q11EdgeS001G032082P07LogP2 : Rat := ((1569331270838326357440407689847808270497689761 : Rat) / 15999635854083906453505817456539904614051250647201)
def q11EdgeS001G032082P07LogP3 : Rat := ((62168722477423925972118765114878457558289263361301682211647405680241 : Rat) / 63997815136934946645751361549322662151891930826454704899076262280689870449)
def q11EdgeS001G032082P07LogP4 : Rat := ((2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121 : Rat) / 255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401)
def q11EdgeS001G032082P07LogP5 : Rat := ((97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401 : Rat) / 1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249)
def q11EdgeS001G032082P07LogP6 : Rat := ((3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081 : Rat) / 4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601)
theorem q11EdgeS001G032082P07LogH6_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 6 0 = q11EdgeS001G032082P07LogH6 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082P07LogH5_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 5 1 = q11EdgeS001G032082P07LogH5 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3999954481501496593437649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH6)) = q11EdgeS001G032082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 5 0 q11EdgeS001G032082P07LogH6 q11EdgeS001G032082P07LogH5 q11EdgeS001G032082P07LogH6_exact hBridge32
theorem q11EdgeS001G032082P07LogH4_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 4 2 = q11EdgeS001G032082P07LogH4 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH4 = N3.frac (44356032370631479850077268) (395995493668648162750327251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43999499296516462527814139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (1 : Int) * (43999499296516462527814139 : Int) = (39614786012779702473681 : Int) * 3999954481501496593437649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH5) = N3.frac (39614786012779702473681) (43999499296516462527814139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43999499296516462527814139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395995493668648162750327251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43999499296516462527814139 + (39614786012779702473681 : Int) * 9) * (395995493668648162750327251 : Int) = (44356032370631479850077268 : Int) * 9 * 43999499296516462527814139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH5)) = N3.frac (44356032370631479850077268) (395995493668648162750327251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395995493668648162750327251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395995493668648162750327251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44356032370631479850077268 : Int) * 395995493668648162750327251 = (44356032370631479850077268 : Int) * 395995493668648162750327251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH5)) = q11EdgeS001G032082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 4 1 q11EdgeS001G032082P07LogH5 q11EdgeS001G032082P07LogH4 q11EdgeS001G032082P07LogH5_exact hBridge32
theorem q11EdgeS001G032082P07LogH3_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 3 3 = q11EdgeS001G032082P07LogH3 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH3 = N3.frac (25337524328086923944241463889206915364654347916785) (175995994394922970988563992021938950754563757119211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH4 = N3.frac (44356032370631479850077268) (395995493668648162750327251) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395995493668648162750327251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (44356032370631479850077268 : Int) * (175995994394922970988563992021938950754563757119211 : Int) = (195239414526499517303750743215636685430954042612 : Int) * 3999954481501496593437649 * 395995493668648162750327251 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH4) = N3.frac (195239414526499517303750743215636685430954042612) (175995994394922970988563992021938950754563757119211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175995994394922970988563992021938950754563757119211 + (195239414526499517303750743215636685430954042612 : Int) * 7) * (175995994394922970988563992021938950754563757119211 : Int) = (25337524328086923944241463889206915364654347916785 : Int) * 7 * 175995994394922970988563992021938950754563757119211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH4)) = N3.frac (25337524328086923944241463889206915364654347916785) (175995994394922970988563992021938950754563757119211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25337524328086923944241463889206915364654347916785 : Int) * 175995994394922970988563992021938950754563757119211 = (25337524328086923944241463889206915364654347916785 : Int) * 175995994394922970988563992021938950754563757119211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH4)) = q11EdgeS001G032082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 3 2 q11EdgeS001G032082P07LogH4 q11EdgeS001G032082P07LogH3 q11EdgeS001G032082P07LogH4_exact hBridge32
theorem q11EdgeS001G032082P07LogH2_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 2 4 = q11EdgeS001G032082P07LogH2 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH2 = N3.frac (708994669528038229622175009560820645707166040130481295686017231455791752864) (3519879832531422065516324885212746418354056195455008769449194425437942874695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH3 = N3.frac (25337524328086923944241463889206915364654347916785) (175995994394922970988563992021938950754563757119211) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175995994394922970988563992021938950754563757119211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (703975966506284413103264977042549283670811239091001753889838885087588574939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (25337524328086923944241463889206915364654347916785 : Int) * (703975966506284413103264977042549283670811239091001753889838885087588574939 : Int) = (1003740604350763303782006503654272407270960207895908359235669273640635585 : Int) * 3999954481501496593437649 * 175995994394922970988563992021938950754563757119211 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH3) = N3.frac (1003740604350763303782006503654272407270960207895908359235669273640635585) (703975966506284413103264977042549283670811239091001753889838885087588574939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (703975966506284413103264977042549283670811239091001753889838885087588574939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3519879832531422065516324885212746418354056195455008769449194425437942874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 703975966506284413103264977042549283670811239091001753889838885087588574939 + (1003740604350763303782006503654272407270960207895908359235669273640635585 : Int) * 5) * (3519879832531422065516324885212746418354056195455008769449194425437942874695 : Int) = (708994669528038229622175009560820645707166040130481295686017231455791752864 : Int) * 5 * 703975966506284413103264977042549283670811239091001753889838885087588574939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH3)) = N3.frac (708994669528038229622175009560820645707166040130481295686017231455791752864) (3519879832531422065516324885212746418354056195455008769449194425437942874695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3519879832531422065516324885212746418354056195455008769449194425437942874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3519879832531422065516324885212746418354056195455008769449194425437942874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (708994669528038229622175009560820645707166040130481295686017231455791752864 : Int) * 3519879832531422065516324885212746418354056195455008769449194425437942874695 = (708994669528038229622175009560820645707166040130481295686017231455791752864 : Int) * 3519879832531422065516324885212746418354056195455008769449194425437942874695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH3)) = q11EdgeS001G032082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 2 3 q11EdgeS001G032082P07LogH3 q11EdgeS001G032082P07LogH2 q11EdgeS001G032082P07LogH3_exact hBridge32
theorem q11EdgeS001G032082P07LogH1_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 1 5 = q11EdgeS001G032082P07LogH1 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH1 = N3.frac (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207) (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH2 = N3.frac (708994669528038229622175009560820645707166040130481295686017231455791752864) (3519879832531422065516324885212746418354056195455008769449194425437942874695) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3519879832531422065516324885212746418354056195455008769449194425437942874695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (708994669528038229622175009560820645707166040130481295686017231455791752864 : Int) * (14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055 : Int) = (28086672117554696398295437134189509723767120777600674142208004946921355156990620092870459816372384 : Int) * 3999954481501496593437649 * 3519879832531422065516324885212746418354056195455008769449194425437942874695 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH2) = N3.frac (28086672117554696398295437134189509723767120777600674142208004946921355156990620092870459816372384) (14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055 + (28086672117554696398295437134189509723767120777600674142208004946921355156990620092870459816372384 : Int) * 3) * (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 : Int) = (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207 : Int) * 3 * 14079359110480799009588689923387539725778470202202059268250064466419302612950678133981658675302392055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH2)) = N3.frac (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207) (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207 : Int) * 42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 = (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207 : Int) * 42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH2)) = q11EdgeS001G032082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 1 4 q11EdgeS001G032082P07LogH2 q11EdgeS001G032082P07LogH1 q11EdgeS001G032082P07LogH2_exact hBridge32
theorem q11EdgeS001G032082P07LogH0_exact : hsum (q11EdgeS001G032082P07LogY ^ 2) 0 6 = q11EdgeS001G032082P07LogH0 := by
  have hBridge1 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt2 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge6 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge8 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082P07LogH0 = N3.frac (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684) (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082P07LogH1 = N3.frac (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207) (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165) := rfl
  have hInt19 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39614786012779702473681 : Int) * (14163619126833463098783576234790108254949771564534861290676688481260066678421649994260270054751509207 : Int) * (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) = (187029580292007112229559122167982731435490477265181697815177616580134546659255065143876662699194291027593884506821982226989 : Int) * 3999954481501496593437649 * 42238077331442397028766069770162619177335410606606177804750193399257907838852034401944976025907176165 := rfl
  have hBridge23 : ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH1) = N3.frac (187029580292007112229559122167982731435490477265181697815177616580134546659255065143876662699194291027593884506821982226989) (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 + (187029580292007112229559122167982731435490477265181697815177616580134546659255065143876662699194291027593884506821982226989 : Int) * 1) * (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) = (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684 : Int) * 1 * 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH1)) = N3.frac (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684) (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684 : Int) * 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 = (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684 : Int) * 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082P07LogY ^ 2) * q11EdgeS001G032082P07LogH1)) = q11EdgeS001G032082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 0 5 q11EdgeS001G032082P07LogH1 q11EdgeS001G032082P07LogH0 q11EdgeS001G032082P07LogH1_exact hBridge32
theorem q11EdgeS001G032082P07LogP0_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P07LogP0 := by
  have hBridge1 : q11EdgeS001G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082P07LogP1_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P07LogP1 := by
  have hBridge1 : q11EdgeS001G032082P07LogP1 = N3.frac (39614786012779702473681) (3999954481501496593437649) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39614786012779702473681 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP0 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39614786012779702473681 : Int) * 3999954481501496593437649 = (39614786012779702473681 : Int) * 3999954481501496593437649 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP0 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 0 q11EdgeS001G032082P07LogP0 q11EdgeS001G032082P07LogP1 q11EdgeS001G032082P07LogP0_exact hBridge19
theorem q11EdgeS001G032082P07LogP2_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P07LogP2 := by
  have hBridge1 : q11EdgeS001G032082P07LogP2 = N3.frac (1569331270838326357440407689847808270497689761) (15999635854083906453505817456539904614051250647201) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP1 = N3.frac (39614786012779702473681) (3999954481501496593437649) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15999635854083906453505817456539904614051250647201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39614786012779702473681 : Int) * (39614786012779702473681 : Int) * (15999635854083906453505817456539904614051250647201 : Int) = (1569331270838326357440407689847808270497689761 : Int) * 3999954481501496593437649 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP1 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (1569331270838326357440407689847808270497689761) (15999635854083906453505817456539904614051250647201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15999635854083906453505817456539904614051250647201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15999635854083906453505817456539904614051250647201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1569331270838326357440407689847808270497689761 : Int) * 15999635854083906453505817456539904614051250647201 = (1569331270838326357440407689847808270497689761 : Int) * 15999635854083906453505817456539904614051250647201 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP1 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 1 q11EdgeS001G032082P07LogP1 q11EdgeS001G032082P07LogP2 q11EdgeS001G032082P07LogP1_exact hBridge19
theorem q11EdgeS001G032082P07LogP3_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P07LogP3 := by
  have hBridge1 : q11EdgeS001G032082P07LogP3 = N3.frac (62168722477423925972118765114878457558289263361301682211647405680241) (63997815136934946645751361549322662151891930826454704899076262280689870449) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP2 = N3.frac (1569331270838326357440407689847808270497689761) (15999635854083906453505817456539904614051250647201) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (15999635854083906453505817456539904614051250647201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63997815136934946645751361549322662151891930826454704899076262280689870449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1569331270838326357440407689847808270497689761 : Int) * (39614786012779702473681 : Int) * (63997815136934946645751361549322662151891930826454704899076262280689870449 : Int) = (62168722477423925972118765114878457558289263361301682211647405680241 : Int) * 15999635854083906453505817456539904614051250647201 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP2 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (62168722477423925972118765114878457558289263361301682211647405680241) (63997815136934946645751361549322662151891930826454704899076262280689870449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63997815136934946645751361549322662151891930826454704899076262280689870449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63997815136934946645751361549322662151891930826454704899076262280689870449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62168722477423925972118765114878457558289263361301682211647405680241 : Int) * 63997815136934946645751361549322662151891930826454704899076262280689870449 = (62168722477423925972118765114878457558289263361301682211647405680241 : Int) * 63997815136934946645751361549322662151891930826454704899076262280689870449 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP2 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 2 q11EdgeS001G032082P07LogP2 q11EdgeS001G032082P07LogP3 q11EdgeS001G032082P07LogP2_exact hBridge19
theorem q11EdgeS001G032082P07LogP4_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P07LogP4 := by
  have hBridge1 : q11EdgeS001G032082P07LogP4 = N3.frac (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121) (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP3 = N3.frac (62168722477423925972118765114878457558289263361301682211647405680241) (63997815136934946645751361549322662151891930826454704899076262280689870449) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (63997815136934946645751361549322662151891930826454704899076262280689870449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62168722477423925972118765114878457558289263361301682211647405680241 : Int) * (39614786012779702473681 : Int) * (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 : Int) = (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121 : Int) * 63997815136934946645751361549322662151891930826454704899076262280689870449 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP3 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121) (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121 : Int) * 255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 = (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121 : Int) * 255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP3 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 3 q11EdgeS001G032082P07LogP3 q11EdgeS001G032082P07LogP4 q11EdgeS001G032082P07LogP3_exact hBridge19
theorem q11EdgeS001G032082P07LogP5_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P07LogP5 := by
  have hBridge1 : q11EdgeS001G032082P07LogP5 = N3.frac (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401) (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP4 = N3.frac (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121) (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2462800637631036435095648980032556317357042926350933892479389072486228548787942038204237121 : Int) * (39614786012779702473681 : Int) * (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 : Int) = (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401 : Int) * 255988347463287254719794362243409813195972185494582895786364808480350956599103238799666521369134401 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP4 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401) (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401 : Int) * 1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 = (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401 : Int) * 1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP4 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 4 q11EdgeS001G032082P07LogP4 q11EdgeS001G032082P07LogP5 q11EdgeS001G032082P07LogP4_exact hBridge19
theorem q11EdgeS001G032082P07LogP6_exact : (q11EdgeS001G032082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P07LogP6 := by
  have hBridge1 : q11EdgeS001G032082P07LogP6 = N3.frac (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081) (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601) := rfl
  have hBridge2 : q11EdgeS001G032082P07LogP5 = N3.frac (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401) (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249) := rfl
  have hBridge3 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hInt4 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge8 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge10 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge9.trans hBridge8
  have hInt11 : (1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97563320251890914735433524300479696619009465665047752212692340481703782519284778425616263501615044142339185712401 : Int) * (39614786012779702473681 : Int) * (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 : Int) = (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081 : Int) * 1023941737647938121719201653755324541079143015382432608910327307584141326367219804863697420374090505731418731871276094463249 * 3999954481501496593437649 := rfl
  have hBridge15 : (q11EdgeS001G032082P07LogP5 * (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081) (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081 : Int) * 4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 = (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081 : Int) * 4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 := rfl
  have hBridge19 : (q11EdgeS001G032082P07LogP5 * (q11EdgeS001G032082P07LogY ^ 2)) = q11EdgeS001G032082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07LogY ^ 2) 5 q11EdgeS001G032082P07LogP5 q11EdgeS001G032082P07LogP6 q11EdgeS001G032082P07LogP5_exact hBridge19
def q11EdgeS001G032082P07LogPositive : QI := ⟨((542554463281 : Rat) / 1099511627776), ((135638615821 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P07LogPositive_exact : logPos q11EdgeS001G032082P07LogArgument q11EdgeS001G032082P07LogK = q11EdgeS001G032082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082P07LogArgument q11EdgeS001G032082P07LogK q11EdgeS001G032082P07LogDown q11EdgeS001G032082P07LogUp q11EdgeS001G032082P07LogY q11EdgeS001G032082P07LogH0 q11EdgeS001G032082P07LogP6 q11EdgeS001G032082P07LogPositive
    q11EdgeS001G032082P07LogDown_exact q11EdgeS001G032082P07LogUp_exact q11EdgeS001G032082P07LogY_exact q11EdgeS001G032082P07LogH0_exact q11EdgeS001G032082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07LogDown = N3.frac (900476992567) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P07LogUp = N3.frac (112559624071) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G032082P07LogY = N3.frac (-199034635209) (1999988620343) := rfl
  have hBridge7 : q11EdgeS001G032082P07LogH0 = N3.frac (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684) (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695) := rfl
  have hBridge8 : q11EdgeS001G032082P07LogP6 = N3.frac (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081) (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900476992567 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900476992566 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999988620343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999988620342 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199034635209 : Int) * 1 < (0 : Int) * 1999988620343 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199034635208 rfl
  have hBridge16 : q11EdgeS001G032082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082P07LogY) = N3.frac (199034635209) (1999988620343) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199034635209) (1999988620343))
  have hInt18 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199034635209 : Int) * (56503825150928603806785650078710832490788356323298975187883179533707907496856344332647234783274172106255624137427007177705684 : Int) * (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) = (-11246218226828194026287270582272132681800765353632519993963870875398608087795518808525736924371551019800071337097399657479275452505827956 : Int) * 1999988620343 * 56316795570636596694556090956542849759352865846033793490068001917127772950197089267503358120574977815228030252920185195478695 := rfl
  have hBridge22 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0) = N3.frac (-11246218226828194026287270582272132681800765353632519993963870875398608087795518808525736924371551019800071337097399657479275452505827956) (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11246218226828194026287270582272132681800765353632519993963870875398608087795518808525736924371551019800071337097399657479275452505827956 : Int) * (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) = (-22492436453656388052574541164544265363601530707265039987927741750797216175591037617051473848743102039600142674194799314958550905011655912 : Int) * 1 * 112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) = N3.frac (-22492436453656388052574541164544265363601530707265039987927741750797216175591037617051473848743102039600142674194799314958550905011655912) (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8191394076709936255998831343255971099438905641678839355680090960750770134077269961365506914518610514983580668173031078769835644409598815638329146226613367949143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199034635209 : Int) * (3864950054474954887752067609451492543071759718312086064254398346755365304791038694971403325668828771407774475975479261900510311937818081 : Int) * (8191394076709936255998831343255971099438905641678839355680090960750770134077269961365506914518610514983580668173031078769835644409598815638329146226613367949143 : Int) = (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 1999988620343 * 4095720342301299783690511957738102278769334477543656038344166648107588219065150081817045757218040480779232025463102132069127279889166648676403461601 := rfl
  have hBridge32 : ((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) = N3.frac (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929) (8191394076709936255998831343255971099438905641678839355680090960750770134077269961365506914518610514983580668173031078769835644409598815638329146226613367949143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999988620343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199034635209 : Int) * (-199034635209 : Int) * (3999954481501496593437649 : Int) = (39614786012779702473681 : Int) * 1999988620343 * 1999988620343 := rfl
  have hBridge37 : (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) = N3.frac (39614786012779702473681) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082P07LogY ^ 2) = (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogY) := pow_two q11EdgeS001G032082P07LogY
  have hBridge39 : (q11EdgeS001G032082P07LogY ^ 2) = N3.frac (39614786012779702473681) (3999954481501496593437649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3999954481501496593437649 - (39614786012779702473681 : Int) * 1) * (3999954481501496593437649 : Int) = (3960339695488716890963968 : Int) * 1 * 3999954481501496593437649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2)) = N3.frac (3960339695488716890963968) (3999954481501496593437649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8191394076709936255998831343255971099438905641678839355680090960750770134077269961365506914518610514983580668173031078769835644409598815638329146226613367949143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3999954481501496593437649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8110268072652658866864930526423743738299350517789693736944667481338789920941789785051199241020703353802625952870154095120079841646830609879381460979650685566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3960339695488716890963968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 3999954481501496593437649 * (8110268072652658866864930526423743738299350517789693736944667481338789920941789785051199241020703353802625952870154095120079841646830609879381460979650685566976 : Int) = (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 8191394076709936255998831343255971099438905641678839355680090960750770134077269961365506914518610514983580668173031078769835644409598815638329146226613367949143 * (3960339695488716890963968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))) = N3.frac (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929) (8110268072652658866864930526423743738299350517789693736944667481338789920941789785051199241020703353802625952870154095120079841646830609879381460979650685566976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8110268072652658866864930526423743738299350517789693736944667481338789920941789785051199241020703353802625952870154095120079841646830609879381460979650685566976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * (4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 : Int) = (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 1 * 8110268072652658866864930526423743738299350517789693736944667481338789920941789785051199241020703353802625952870154095120079841646830609879381460979650685566976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2)))) = N3.frac (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929) (4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G032082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G032082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G032082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((112559624071 : Int) * 1099511627776 - (900476992567 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900476992567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900476992567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900476992567 : Int) = (1 : Int) * 1099511627776 * (900476992567 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) / q11EdgeS001G032082P07LogDown) = N3.frac (1) (900476992567) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22492436453656388052574541164544265363601530707265039987927741750797216175591037617051473848743102039600142674194799314958550905011655912 : Int) * 4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 - (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385) * (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) = (-44538844467878736795215773703526979554258536115379312143104850840004589106996000590757242791695561759484542432349441176215273804480032759919798318012892970855503 : Int) * 112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 * 4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) = N3.frac (-44538844467878736795215773703526979554258536115379312143104850840004589106996000590757242791695561759484542432349441176215273804480032759919798318012892970855503) (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44538844467878736795215773703526979554258536115379312143104850840004589106996000590757242791695561759484542432349441176215273804480032759919798318012892970855503 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) * (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Int) = (10495702300653066455134567085185010353088387760027267634259767532143911124743882271412807185594731603327304440255731835052513707190779768150056907269879480358800944466262358753 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogK : Rat) * L2.lo)) = N3.frac (10495702300653066455134567085185010353088387760027267634259767532143911124743882271412807185594731603327304440255731835052513707190779768150056907269879480358800944466262358753) (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22492436453656388052574541164544265363601530707265039987927741750797216175591037617051473848743102039600142674194799314958550905011655912 : Int) * 4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 + (769258924193427324110464318682682498890871415843946647014686709520226822202619486625836683611304760459430042212320649321312641987486419643239413929 : Int) * 112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385) * (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) = (-44538844467794118313554496697874828479203441040501316287362016708832973568948775640314954648166719724287298908698903871571918533054688369301174811852136635323313 : Int) * 112632950275456260425370150531003353259169667723912292100755678027487053643912831414048453671688195322565740601479306536001488974500092385 * 4055134036326329433432465263211871869149675258894846868472333740669394960470894892525599620510351676901312976435077047560039920823415304939690730489825342783488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) = N3.frac (-44538844467794118313554496697874828479203441040501316287362016708832973568948775640314954648166719724287298908698903871571918533054688369301174811852136635323313) (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900476992567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44538844467794118313554496697874828479203441040501316287362016708832973568948775640314954648166719724287298908698903871571918533054688369301174811852136635323313 : Int) * 900476992567 + (1 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) * (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) = (-44538844467546435836557336336912051470448109745108308295047449002339459444653421945869384989082892758025911685648827697904911561768731023123750184783949171151793 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 * 900476992567 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) / q11EdgeS001G032082P07LogDown)) = N3.frac (-44538844467546435836557336336912051470448109745108308295047449002339459444653421945869384989082892758025911685648827697904911561768731023123750184783949171151793) (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44538844467546435836557336336912051470448109745108308295047449002339459444653421945869384989082892758025911685648827697904911561768731023123750184783949171151793 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840) * (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Int) = (10495702300684757144114809789444203411354952316125028483340867421603935599851891323748992118822134120698247388199293657995241221115877326592349152073711691040276868975019033887 : Int) * 223032371997948118838785589476652952803232139239216577765978355736816722825899219088907979128069342229572213703929237615802195645287841771682990176940393853091840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) / q11EdgeS001G032082P07LogDown)) + ((q11EdgeS001G032082P07LogK : Rat) * L2.hi)) = N3.frac (10495702300684757144114809789444203411354952316125028483340867421603935599851891323748992118822134120698247388199293657995241221115877326592349152073711691040276868975019033887) (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542554463281 : Int) * 21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 ≤ (10495702300653066455134567085185010353088387760027267634259767532143911124743882271412807185594731603327304440255731835052513707190779768150056907269879480358800944466262358753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10462986781270755035005106359242652728984692683654469850341653155760177728484871446568631479315610217749284883003157410152554241731049200355598286959211073666305587188311523328 rfl
  have hInt115 : (10495702300653066455134567085185010353088387760027267634259767532143911124743882271412807185594731603327304440255731835052513707190779768150056907269879480358800944466262358753 : Int) * 1099511627776 < ((542554463281 : Int)+1) * 21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10807037708890007641118092100063392116904602821794498823934541963794029389158410403188370314361657069464251732743267991134734008742721110206820667598245310333694412811688476671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogK : Rat) * L2.lo))) = N3.frac (542554463281) 1099511627776 := root129_rdn_cert (542554463281 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542554463284 : Int)-1) * 21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 < (10495702300684757144114809789444203411354952316125028483340867421603935599851891323748992118822134120698247388199293657995241221115877326592349152073711691040276868975019033887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2767218826958830946332237147540571027641999434680545798434439223458790041900179265681838934846672340775903374558537864583701163271545624193392147014466312443850629678274445311 rfl
  have hInt119 : (10495702300684757144114809789444203411354952316125028483340867421603935599851891323748992118822134120698247388199293657995241221115877326592349152073711691040276868975019033887 : Int) * 1099511627776 ≤ (542554463284 : Int) * 21270024490160762676123198459306044845889295505448968674276195119554207117643281849757001793677267287213536615746425401287288250473770310562418954557456384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18502805663201931729790961311765473818247296070768422875841755896095417075743102584075162858830594946437633241187887536703587087202224686369026807542990071556149370321725554688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) / q11EdgeS001G032082P07LogDown)) + ((q11EdgeS001G032082P07LogK : Rat) * L2.hi))) = N3.frac (542554463284) 1099511627776 := root129_rup_cert (542554463284 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082P07LogPositive.lo = N3.frac (542554463281) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G032082P07LogPositive.hi = N3.frac (135638615821) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542554463281 : Int) * 1099511627776 = (542554463281 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogK : Rat) * L2.lo))) = q11EdgeS001G032082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542554463284 : Int) * 274877906944 = (135638615821 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082P07LogY * q11EdgeS001G032082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082P07LogY) * q11EdgeS001G032082P07LogP6) / ((1 : Rat) - (q11EdgeS001G032082P07LogY ^ 2))))) + ((q11EdgeS001G032082P07LogUp - q11EdgeS001G032082P07LogDown) / q11EdgeS001G032082P07LogDown)) + ((q11EdgeS001G032082P07LogK : Rat) * L2.hi))) = q11EdgeS001G032082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082P07LogValue : QI := ⟨((542554463281 : Rat) / 1099511627776), ((135638615821 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082P07LogValue_exact : logI q11EdgeS001G032082P07LogArgument = q11EdgeS001G032082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082P07LogArgument q11EdgeS001G032082P07LogK q11EdgeS001G032082P07LogPositive q11EdgeS001G032082P07LogValue q11EdgeS001G032082P07LogK_exact q11EdgeS001G032082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07LogArgument = N3.frac (643798541376288137667349991069669981887769) (393049454917308283804341168719708531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393049454917308283804341168719708531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393049454917308283804341168719708531640624 rfl
  have hInt7 : (0 : Int) * 393049454917308283804341168719708531640625 < (643798541376288137667349991069669981887769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643798541376288137667349991069669981887768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P07LogPositive.lo = N3.frac (542554463281) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G032082P07LogPositive.hi = N3.frac (135638615821) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082P07LogValue.lo = N3.frac (542554463281) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G032082P07LogValue.hi = N3.frac (135638615821) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542554463281 : Int) * 1099511627776 = (542554463281 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G032082P07LogPositive.lo = q11EdgeS001G032082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135638615821 : Int) * 274877906944 = (135638615821 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082P07LogPositive.hi = q11EdgeS001G032082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082P07AtanMagnitude : Rat := ((798405493956188906363 : Rat) / 79669370506250000000)
def q11EdgeS001G032082P07AtanReduced : Rat := ((79669370506250000000 : Rat) / 798405493956188906363)
def q11EdgeS001G032082P07AtanRatio : Rat := ((79669370506250000000 : Rat) / 798405493956188906363)
def q11EdgeS001G032082P07AtanDown : Rat := ((109715426449 : Rat) / 1099511627776)
def q11EdgeS001G032082P07AtanUp : Rat := ((54857713225 : Rat) / 549755813888)
def q11EdgeS001G032082P07AtanIndex : Nat := 0
theorem q11EdgeS001G032082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082P07AtanArgument = q11EdgeS001G032082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082P07AtanArgument = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (79669370506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79669370506249999999 rfl
  have hInt5 : (0 : Int) * 79669370506250000000 ≤ (798405493956188906363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798405493956188906363 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082P07AtanMagnitude = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hInt8 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798405493956188906363 : Int) * 79669370506250000000 = (798405493956188906363 : Int) * 79669370506250000000 := rfl
  have hBridge11 : q11EdgeS001G032082P07AtanArgument = q11EdgeS001G032082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082P07AtanMagnitude = q11EdgeS001G032082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G032082P07AtanMagnitude = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (79669370506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79669370506249999999 rfl
  have hInt5 : (1 : Int) * 79669370506250000000 < (798405493956188906363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718736123449938906362 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (79669370506250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 79669370506250000000 * (798405493956188906363 : Int) = (79669370506250000000 : Int) * 1 * (798405493956188906363 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082P07AtanMagnitude) = N3.frac (79669370506250000000) (798405493956188906363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082P07AtanReduced = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hInt14 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (79669370506250000000 : Int) * 798405493956188906363 = (79669370506250000000 : Int) * 798405493956188906363 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082P07AtanMagnitude) = q11EdgeS001G032082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082P07AtanIndex_exact : atIdx q11EdgeS001G032082P07AtanReduced = q11EdgeS001G032082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G032082P07AtanReduced = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (798405493956188906363 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798405493956188906362 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (79669370506250000000 : Int) * 8 < (1 : Int) * 798405493956188906363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161050529906188906362 rfl
  have hBridge13 : q11EdgeS001G032082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082P07AtanIndex]
theorem q11EdgeS001G032082P07AtanRatio_exact : (q11EdgeS001G032082P07AtanReduced - (q11EdgeS001G032082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082P07AtanReduced * ((q11EdgeS001G032082P07AtanIndex : Rat) / 4)) = q11EdgeS001G032082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G032082P07AtanReduced = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((79669370506250000000 : Int) * 1 - (0 : Int) * 798405493956188906363) * (798405493956188906363 : Int) = (79669370506250000000 : Int) * 798405493956188906363 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082P07AtanReduced - ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (79669370506250000000) (798405493956188906363) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79669370506250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 798405493956188906363 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082P07AtanReduced * ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082P07AtanReduced * ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (79669370506250000000 : Int) * 1 * (798405493956188906363 : Int) = (79669370506250000000 : Int) * 798405493956188906363 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P07AtanReduced - ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P07AtanReduced * ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (79669370506250000000) (798405493956188906363) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082P07AtanRatio = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hInt35 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (798405493956188906363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (79669370506250000000 : Int) * 798405493956188906363 = (79669370506250000000 : Int) * 798405493956188906363 := rfl
  have hBridge38 : ((q11EdgeS001G032082P07AtanReduced - ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082P07AtanReduced * ((q11EdgeS001G032082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082P07AtanDown_exact : rdn q11EdgeS001G032082P07AtanRatio = q11EdgeS001G032082P07AtanDown := by
  have hBridge1 : q11EdgeS001G032082P07AtanRatio = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hInt2 : 0 < (798405493956188906363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109715426449 : Int) * 798405493956188906363 ≤ (79669370506250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 588424697180525405013 rfl
  have hInt4 : (79669370506250000000 : Int) * 1099511627776 < ((109715426449 : Int)+1) * 798405493956188906363 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209980796775663501349 rfl
  have hBridge5 : (rdn q11EdgeS001G032082P07AtanRatio) = N3.frac (109715426449) 1099511627776 := root129_rdn_cert (109715426449 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109715426449 : Int) * 1099511627776 = (109715426449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082P07AtanRatio) = q11EdgeS001G032082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082P07AtanUp_exact : rup q11EdgeS001G032082P07AtanRatio = q11EdgeS001G032082P07AtanUp := by
  have hBridge1 : q11EdgeS001G032082P07AtanRatio = N3.frac (79669370506250000000) (798405493956188906363) := rfl
  have hInt2 : 0 < (798405493956188906363 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109715426450 : Int)-1) * 798405493956188906363 < (79669370506250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 588424697180525405012 rfl
  have hInt4 : (79669370506250000000 : Int) * 1099511627776 ≤ (109715426450 : Int) * 798405493956188906363 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209980796775663501350 rfl
  have hBridge5 : (rup q11EdgeS001G032082P07AtanRatio) = N3.frac (109715426450) 1099511627776 := root129_rup_cert (109715426450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082P07AtanUp = N3.frac (54857713225) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109715426450 : Int) * 549755813888 = (54857713225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082P07AtanRatio) = q11EdgeS001G032082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082P07AtanH0 : Rat := ((8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G032082P07AtanH1 : Rat := ((2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G032082P07AtanH2 : Rat := ((1215783477948539908883251775390896518928364368055006444242886105389727677093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G032082P07AtanH3 : Rat := ((143577254961222189693451235846520569675013432129535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G032082P07AtanH4 : Rat := ((13189846742552947563021527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082P07AtanP1 : Rat := ((12037474800885928749601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082P07AtanP2 : Rat := ((144900799581963729996619964858969591357659201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082P07AtanP3 : Rat := ((1744239723596110718538151142994771511358019909406407751916222728801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082P07AtanP4 : Rat := ((20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082P07AtanP5 : Rat := ((252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082P07AtanP6 : Rat := ((3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082P07AtanH6_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 6 0 = q11EdgeS001G032082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082P07AtanH5_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 5 1 = q11EdgeS001G032082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12037474800885928749601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH6)) = q11EdgeS001G032082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 5 0 q11EdgeS001G032082P07AtanH6 q11EdgeS001G032082P07AtanH5 q11EdgeS001G032082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64fb2195ca254878 : q11EdgeS001G032082P07AtanH4 = N3.frac (13189846742552947563021527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanH4_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 4 2 = q11EdgeS001G032082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH4 = N3.frac (13189846742552947563021527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64fb2195ca254878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12037474800885928749601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12037474800885928749601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH5) = N3.frac (-12037474800885928749601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12037474800885928749601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13189846742552947563021527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH5)) = N3.frac (13189846742552947563021527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13189846742552947563021527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13189846742552947563021527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH5)) = q11EdgeS001G032082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 4 1 q11EdgeS001G032082P07AtanH5 q11EdgeS001G032082P07AtanH4 q11EdgeS001G032082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ed5f34fe1329f365 : q11EdgeS001G032082P07AtanH3 = N3.frac (143577254961222189693451235846520569675013432129535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanH3_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 3 3 = q11EdgeS001G032082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH3 = N3.frac (143577254961222189693451235846520569675013432129535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed5f34fe1329f365
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH4 = N3.frac (13189846742552947563021527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64fb2195ca254878
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12037474800885928749601 : Int) * (13189846742552947563021527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-158772447791028458387651798913064181560555660727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH4) = N3.frac (-158772447791028458387651798913064181560555660727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-158772447791028458387651798913064181560555660727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143577254961222189693451235846520569675013432129535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH4)) = N3.frac (143577254961222189693451235846520569675013432129535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143577254961222189693451235846520569675013432129535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143577254961222189693451235846520569675013432129535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH4)) = q11EdgeS001G032082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 3 2 q11EdgeS001G032082P07AtanH4 q11EdgeS001G032082P07AtanH3 q11EdgeS001G032082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e8408968107b353 : q11EdgeS001G032082P07AtanH2 = N3.frac (1215783477948539908883251775390896518928364368055006444242886105389727677093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanH2_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 2 4 = q11EdgeS001G032082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH2 = N3.frac (1215783477948539908883251775390896518928364368055006444242886105389727677093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e8408968107b353
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH3 = N3.frac (143577254961222189693451235846520569675013432129535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ed5f34fe1329f365
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12037474800885928749601 : Int) * (143577254961222189693451235846520569675013432129535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1728307588576086303594678524789202508016394495959498747077398421211565535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH3) = N3.frac (-1728307588576086303594678524789202508016394495959498747077398421211565535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1728307588576086303594678524789202508016394495959498747077398421211565535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215783477948539908883251775390896518928364368055006444242886105389727677093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH3)) = N3.frac (1215783477948539908883251775390896518928364368055006444242886105389727677093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215783477948539908883251775390896518928364368055006444242886105389727677093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215783477948539908883251775390896518928364368055006444242886105389727677093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH3)) = q11EdgeS001G032082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 2 3 q11EdgeS001G032082P07AtanH3 q11EdgeS001G032082P07AtanH2 q11EdgeS001G032082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ad014d042200bbc : q11EdgeS001G032082P07AtanH1 = N3.frac (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanH1_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 1 5 = q11EdgeS001G032082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH1 = N3.frac (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad014d042200bbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH2 = N3.frac (1215783477948539908883251775390896518928364368055006444242886105389727677093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e8408968107b353
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12037474800885928749601 : Int) * (1215783477948539908883251775390896518928364368055006444242886105389727677093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-14634962979139002386380944306423762713670829341692654559494440980435088304356902904156903780589893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH2) = N3.frac (-14634962979139002386380944306423762713670829341692654559494440980435088304356902904156903780589893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-14634962979139002386380944306423762713670829341692654559494440980435088304356902904156903780589893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH2)) = N3.frac (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH2)) = q11EdgeS001G032082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 1 4 q11EdgeS001G032082P07AtanH2 q11EdgeS001G032082P07AtanH1 q11EdgeS001G032082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_eac2d9ff911a329d : q11EdgeS001G032082P07AtanH0 = N3.frac (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanH0_exact : hsum (-q11EdgeS001G032082P07AtanDown ^ 2) 0 6 = q11EdgeS001G032082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge8 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (-12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082P07AtanH0 = N3.frac (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac2d9ff911a329d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082P07AtanH1 = N3.frac (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8ad014d042200bbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12037474800885928749601 : Int) * (2452430063509512142779869126319408929652452893980241294729338616054228694972282932372364306631155387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-29521065090430830278655559665790397376860952741858617647090255401659481621016389149047728211121048220598530444714845250587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH1) = N3.frac (-29521065090430830278655559665790397376860952741858617647090255401659481621016389149047728211121048220598530444714845250587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-29521065090430830278655559665790397376860952741858617647090255401659481621016389149047728211121048220598530444714845250587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH1)) = N3.frac (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082P07AtanDown ^ 2)) * q11EdgeS001G032082P07AtanH1)) = q11EdgeS001G032082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082P07AtanDown ^ 2) 0 5 q11EdgeS001G032082P07AtanH1 q11EdgeS001G032082P07AtanH0 q11EdgeS001G032082P07AtanH1_exact hBridge33
theorem q11EdgeS001G032082P07AtanP0_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4b35383f9dfa94d1 : q11EdgeS001G032082P07AtanP1 = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP1_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP1 = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b35383f9dfa94d1
  have hBridge2 : q11EdgeS001G032082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP0 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12037474800885928749601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12037474800885928749601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP0 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 0 q11EdgeS001G032082P07AtanP0 q11EdgeS001G032082P07AtanP1 q11EdgeS001G032082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d99f075a5fa8244 : q11EdgeS001G032082P07AtanP2 = N3.frac (144900799581963729996619964858969591357659201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP2_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP2 = N3.frac (144900799581963729996619964858969591357659201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d99f075a5fa8244
  have hBridge2 : q11EdgeS001G032082P07AtanP1 = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b35383f9dfa94d1
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12037474800885928749601 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (144900799581963729996619964858969591357659201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP1 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (144900799581963729996619964858969591357659201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144900799581963729996619964858969591357659201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (144900799581963729996619964858969591357659201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP1 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 1 q11EdgeS001G032082P07AtanP1 q11EdgeS001G032082P07AtanP2 q11EdgeS001G032082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_feffe585f0cab9b9 : q11EdgeS001G032082P07AtanP3 = N3.frac (1744239723596110718538151142994771511358019909406407751916222728801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP3_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP3 = N3.frac (1744239723596110718538151142994771511358019909406407751916222728801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feffe585f0cab9b9
  have hBridge2 : q11EdgeS001G032082P07AtanP2 = N3.frac (144900799581963729996619964858969591357659201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7d99f075a5fa8244
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144900799581963729996619964858969591357659201 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1744239723596110718538151142994771511358019909406407751916222728801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP2 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (1744239723596110718538151142994771511358019909406407751916222728801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1744239723596110718538151142994771511358019909406407751916222728801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1744239723596110718538151142994771511358019909406407751916222728801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP2 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 2 q11EdgeS001G032082P07AtanP2 q11EdgeS001G032082P07AtanP3 q11EdgeS001G032082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_793dde75d5164109 : q11EdgeS001G032082P07AtanP4 = N3.frac (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP4_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP4 = N3.frac (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_793dde75d5164109
  have hBridge2 : q11EdgeS001G032082P07AtanP3 = N3.frac (1744239723596110718538151142994771511358019909406407751916222728801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_feffe585f0cab9b9
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1744239723596110718538151142994771511358019909406407751916222728801 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP3 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP3 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 3 q11EdgeS001G032082P07AtanP3 q11EdgeS001G032082P07AtanP4 q11EdgeS001G032082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6e2f97094c8eddde : q11EdgeS001G032082P07AtanP5 = N3.frac (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP5_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP5 = N3.frac (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e2f97094c8eddde
  have hBridge2 : q11EdgeS001G032082P07AtanP4 = N3.frac (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_793dde75d5164109
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20996241719492420269742783446412016492457785312916023819999864926921564328633686059958401 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP4 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP4 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 4 q11EdgeS001G032082P07AtanP4 q11EdgeS001G032082P07AtanP5 q11EdgeS001G032082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e904ace5f71597f4 : q11EdgeS001G032082P07AtanP6 = N3.frac (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanP6_exact : (q11EdgeS001G032082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G032082P07AtanP6 = N3.frac (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e904ace5f71597f4
  have hBridge2 : q11EdgeS001G032082P07AtanP5 = N3.frac (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e2f97094c8eddde
  have hBridge3 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (109715426449 : Int) * (109715426449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12037474800885928749601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082P07AtanDown ^ 2) = (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanDown) := pow_two q11EdgeS001G032082P07AtanDown
  have hBridge10 : (q11EdgeS001G032082P07AtanDown ^ 2) = N3.frac (12037474800885928749601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252741730611699851960908228296012210217718099929060866838997505559191384013203431105729867617661330512005348001 : Int) * (12037474800885928749601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082P07AtanP5 * (q11EdgeS001G032082P07AtanDown ^ 2)) = N3.frac (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082P07AtanP5 * (q11EdgeS001G032082P07AtanDown ^ 2)) = q11EdgeS001G032082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082P07AtanDown ^ 2) 5 q11EdgeS001G032082P07AtanP5 q11EdgeS001G032082P07AtanP6 q11EdgeS001G032082P07AtanP5_exact hBridge19
def q11EdgeS001G032082P07AtanSeries : QI := ⟨((15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Rat) / (45045 * 2 ^ 520)), ((15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082P07AtanShifted : QI := ⟨((15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Rat) / (45045 * 2 ^ 520)), ((15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082P07AtanPositive : QI := ⟨((4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G032082P07AtanValue : QI := ⟨((1617755391095 : Rat) / 1099511627776), ((1617755391097 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_206080ac8ab1695d : q11EdgeS001G032082P07AtanSeries.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ceabf5d11c25aa6b : q11EdgeS001G032082P07AtanSeries.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanSeries_exact : atser q11EdgeS001G032082P07AtanRatio = q11EdgeS001G032082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082P07AtanRatio q11EdgeS001G032082P07AtanDown q11EdgeS001G032082P07AtanUp q11EdgeS001G032082P07AtanH0 q11EdgeS001G032082P07AtanP6 q11EdgeS001G032082P07AtanSeries
    q11EdgeS001G032082P07AtanDown_exact q11EdgeS001G032082P07AtanUp_exact q11EdgeS001G032082P07AtanH0_exact q11EdgeS001G032082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07AtanDown = N3.frac (109715426449) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082P07AtanUp = N3.frac (54857713225) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082P07AtanH0 = N3.frac (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eac2d9ff911a329d
  have hBridge7 : q11EdgeS001G032082P07AtanP6 = N3.frac (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e904ace5f71597f4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (109715426449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109715426449 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (109715426449 : Int) * (8917974762480707432879104371324645747175569619411400854311144415011684528667338350242673420904556537704805960440855219297253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (978439404126990301133534979961063555175221858068210473103230129626231605380592592754647037012381091861513733626565454427465526989244597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) = N3.frac (978439404126990301133534979961063555175221858068210473103230129626231605380592592754647037012381091861513733626565454427465526989244597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (109715426449 : Int) * (3042372213370636718515979417934738155614682485692763324486246590992520418920471638340229354048876511417729437311658761873550794897601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) = N3.frac (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat)) = N3.frac (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((978439404126990301133534979961063555175221858068210473103230129626231605380592592754647037012381091861513733626565454427465526989244597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) - ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat))) = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((978439404126990301133534979961063555175221858068210473103230129626231605380592592754647037012381091861513733626565454427465526989244597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (333795164806547427266638656259616595594416612643512869339235508566116859931199674016707962131940291239535602793949453178523967676053227002048849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15377188561508281332645425578051450235359330784179147695750059024744481102133605689402965409455159334553565573717412258218810769780968717066518907259547816165721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) + ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat))) = N3.frac (15377188561508281332645425578051450235359330784179147695750059024744481102133605689402965409455159334553565573717412258218810769780968717066518907259547816165721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((54857713225 : Int) * 1099511627776 - (109715426449 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082P07AtanUp - q11EdgeS001G032082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15377188561508281332645425578051450235359330784179147695750059024744481102133605689402965409455159334553565573717412258218810769780968717066518907259547816165721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) + ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P07AtanUp - q11EdgeS001G032082P07AtanDown)) = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082P07AtanSeries.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_206080ac8ab1695d
  have hBridge52 : q11EdgeS001G032082P07AtanSeries.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceabf5d11c25aa6b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) - ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat))) = q11EdgeS001G032082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanH0) + ((q11EdgeS001G032082P07AtanDown * q11EdgeS001G032082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G032082P07AtanUp - q11EdgeS001G032082P07AtanDown)) = q11EdgeS001G032082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_739ee85cdc7984ac : q11EdgeS001G032082P07AtanShifted.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a71645e4ab23e22 : q11EdgeS001G032082P07AtanShifted.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanShifted_exact : atanS q11EdgeS001G032082P07AtanReduced = q11EdgeS001G032082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082P07AtanReduced q11EdgeS001G032082P07AtanRatio q11EdgeS001G032082P07AtanIndex q11EdgeS001G032082P07AtanSeries q11EdgeS001G032082P07AtanShifted
    q11EdgeS001G032082P07AtanIndex_exact q11EdgeS001G032082P07AtanRatio_exact q11EdgeS001G032082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07AtanSeries.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_206080ac8ab1695d
  have hBridge5 : q11EdgeS001G032082P07AtanSeries.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceabf5d11c25aa6b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082P07AtanSeries.lo) = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082P07AtanSeries.hi) = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082P07AtanShifted.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739ee85cdc7984ac
  have hBridge17 : q11EdgeS001G032082P07AtanShifted.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a71645e4ab23e22
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082P07AtanSeries.lo) = q11EdgeS001G032082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082P07AtanSeries.hi) = q11EdgeS001G032082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7793a0b2e5223852 : q11EdgeS001G032082P07AtanPositive.lo = N3.frac (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff349aefd650e09e : q11EdgeS001G032082P07AtanPositive.hi = N3.frac (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082P07AtanPositive_exact : atanP q11EdgeS001G032082P07AtanMagnitude = q11EdgeS001G032082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082P07AtanMagnitude q11EdgeS001G032082P07AtanReduced q11EdgeS001G032082P07AtanShifted q11EdgeS001G032082P07AtanPositive
    q11EdgeS001G032082P07AtanReduced_exact q11EdgeS001G032082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07AtanMagnitude = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79669370506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79669370506249999999 rfl
  have hInt7 : (1 : Int) * 79669370506250000000 < (798405493956188906363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 718736123449938906362 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082P07AtanShifted.lo = N3.frac (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_739ee85cdc7984ac
  have hBridge24 : q11EdgeS001G032082P07AtanShifted.hi = N3.frac (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a71645e4ab23e22
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15377188561648900496094409448114034282575363960421593299086402650234931827379930559378101751813478522966060569558306662331174531109294171130992448071169657143641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P07AtanShifted.hi) = N3.frac (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15377188561505968132153316204380492429471451641171678388624439480559960200059242499563642195714223548375991227499122276491448700070441545970523858396423617642151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P07AtanShifted.lo) = N3.frac (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082P07AtanPositive.lo = N3.frac (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7793a0b2e5223852
  have hBridge46 : q11EdgeS001G032082P07AtanPositive.hi = N3.frac (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff349aefd650e09e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082P07AtanShifted.hi) = q11EdgeS001G032082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082P07AtanShifted.lo) = q11EdgeS001G032082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082P07AtanValue_exact : atanI q11EdgeS001G032082P07AtanArgument = q11EdgeS001G032082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082P07AtanArgument q11EdgeS001G032082P07AtanMagnitude q11EdgeS001G032082P07AtanPositive q11EdgeS001G032082P07AtanValue
    q11EdgeS001G032082P07AtanMagnitude_exact q11EdgeS001G032082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07AtanArgument = N3.frac (798405493956188906363) (79669370506250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (79669370506250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79669370506249999999 rfl
  have hInt7 : (0 : Int) * 79669370506250000000 ≤ (798405493956188906363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798405493956188906363 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082P07AtanPositive.lo = N3.frac (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7793a0b2e5223852
  have hBridge10 : q11EdgeS001G032082P07AtanPositive.hi = N3.frac (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff349aefd650e09e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1617755391095 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2315465500060625475839443695081481000838522301299620331935235786295322788991145045996508868873566678373962734401202173748621022231578332625788887335120287680112748749737951232 rfl
  have hInt13 : (4338977999896488948675898477005230831931247815372338198176402850332178692308117802457411082274247975764443890102709606188046084731860089218235015868974910346190403593645999307 : Int) * 1099511627776 < ((1617755391095 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 633532098593008734855438902790503075393450517980576736910261407222484148189826260497829157302840376803271079329316694223582804190609817975954783170148550719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G032082P07AtanPositive.lo) = N3.frac (1617755391095) 1099511627776 := root129_rdn_cert (1617755391095 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1617755391097 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2363976846657192797983271225511312772299729251693533650704586353607754693434326515136592216893985648021736544821665359483291699080653727317354537515450099385878453218101428223 rfl
  have hInt17 : (4338977999899215167180120493725716521850382177077860130857328552473222538586043714858839143527597728510257662105753208881834739286330642869780998030465620224212282651738749749 : Int) * 1099511627776 ≤ (1617755391097 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 585020751996441412711611372360671303932243567586663418140910839910052243746644791357745809282421407155497268908853508488912127341534423284389132989818739014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G032082P07AtanPositive.hi) = N3.frac (1617755391097) 1099511627776 := root129_rup_cert (1617755391097 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082P07AtanValue.lo = N3.frac (1617755391095) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G032082P07AtanValue.hi = N3.frac (1617755391097) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617755391095 : Int) * 1099511627776 = (1617755391095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082P07AtanPositive.lo) = q11EdgeS001G032082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617755391097 : Int) * 1099511627776 = (1617755391097 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082P07AtanPositive.hi) = q11EdgeS001G032082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082P07 : EV := ⟨⟨((-424589479489 : Rat) / 549755813888), ((-424589479487 : Rat) / 549755813888)⟩, ⟨((542554463281 : Rat) / 2199023255552), ((135638615821 : Rat) / 549755813888)⟩, ⟨((1617755391095 : Rat) / 1099511627776), ((1617755391097 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G032082P07AtU_exact : edge q11EdgeS001G032082P07U q11EdgeS001G032082Y = q11EdgeS001G032082P07 := by
  refine q11Edge082_exact q11EdgeS001G032082P07U q11EdgeS001G032082Y q11EdgeS001G032082P07LogArgument q11EdgeS001G032082P07AtanArgument q11EdgeS001G032082P07LogValue q11EdgeS001G032082P07AtanValue q11EdgeS001G032082P07
    q11EdgeS001G032082P07LogArgument_exact q11EdgeS001G032082P07AtanArgument_exact q11EdgeS001G032082P07LogValue_exact q11EdgeS001G032082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082P07U = N3.frac (798405493956188906363) (626936563710642325625) := rfl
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
  have hInt17 : 0 < (626936563710642325625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626936563710642325624 rfl
  have hInt18 : (0 : Int) * 626936563710642325625 ≤ (798405493956188906363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798405493956188906363 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082P07LogValue.lo = N3.frac (542554463281) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G032082P07LogValue.hi = N3.frac (135638615821) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542554463281 : Int) * (2199023255552 : Int) = (542554463281 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) = N3.frac (542554463281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135638615821 : Int) * (549755813888 : Int) = (135638615821 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) = N3.frac (135638615821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082P07AtanValue.lo = N3.frac (1617755391095) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G032082P07AtanValue.hi = N3.frac (1617755391097) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542554463281 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656468792271 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1656468792271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1378648083355560548204931973120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798405493956188906363 : Int) * (-1656468792271 : Int) * (1378648083355560548204931973120000 : Int) = (-1322533784316139427509046917120373 : Int) * 626936563710642325625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1322533784316139427509046917120373) (1378648083355560548204931973120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (1617755391095 : Int) * (8616550520972253426280824832 : Int) = (1611069420520386586148046875 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.lo) = N3.frac (1611069420520386586148046875) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1378648083355560548204931973120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1378648083355560548204931973120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1322533784316139427509046917120373 : Int) * 8616550520972253426280824832 + (1611069420520386586148046875 : Int) * 1378648083355560548204931973120000) * (1378648083355560548204931973120000 : Int) = (-1064762677032877573725359417120373 : Int) * 1378648083355560548204931973120000 * 8616550520972253426280824832 := rfl
  have hBridge57 : ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.lo)) = N3.frac (-1064762677032877573725359417120373) (1378648083355560548204931973120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135638615821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414117198067 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414117198067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626936563710642325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798405493956188906363 : Int) * (-414117198067 : Int) * (344662020838890137051232993280000 : Int) = (-330633446078436052756794587600321 : Int) * 626936563710642325625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) - (1 : Rat))) = N3.frac (-330633446078436052756794587600321) (344662020838890137051232993280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (1617755391097 : Int) * (8616550520972253426280824832 : Int) = (1611069420522378320410703125 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.hi) = N3.frac (1611069420522378320410703125) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344662020838890137051232993280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330633446078436052756794587600321 : Int) * 8616550520972253426280824832 + (1611069420522378320410703125 : Int) * 344662020838890137051232993280000) * (344662020838890137051232993280000 : Int) = (-266190669257540919940366462600321 : Int) * 344662020838890137051232993280000 * 8616550520972253426280824832 := rfl
  have hBridge77 : ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.hi)) = N3.frac (-266190669257540919940366462600321) (344662020838890137051232993280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1378648083355560548204931973120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-849178958978 : Int) * 1378648083355560548204931973120000 ≤ (-1064762677032877573725359417120373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1339284396215738450677198909079552 rfl
  have hInt80 : (-1064762677032877573725359417120373 : Int) * 1099511627776 < ((-849178958978 : Int)+1) * 1378648083355560548204931973120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39363687139822097527733064040447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.lo))) = N3.frac (-849178958978) 1099511627776 := root129_rdn_cert (-849178958978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344662020838890137051232993280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-849178958974 : Int)-1) * 344662020838890137051232993280000 < (-266190669257540919940366462600321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46824529000283330045602277883903 rfl
  have hInt84 : (-266190669257540919940366462600321 : Int) * 1099511627776 ≤ (-849178958974 : Int) * 344662020838890137051232993280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297837491838606807005630715396096 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.hi))) = N3.frac (-849178958974) 1099511627776 := root129_rup_cert (-849178958974 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082P07.g.lo = N3.frac (-424589479489) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-849178958978 : Int) * 549755813888 = (-424589479489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.lo))) = q11EdgeS001G032082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082P07.g.hi = N3.frac (-424589479487) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-849178958974 : Int) * 549755813888 = (-424589479487 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082P07AtanValue.hi))) = q11EdgeS001G032082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082P07.l.lo = N3.frac (542554463281) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542554463281 : Int) * 2199023255552 = (542554463281 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.lo) = q11EdgeS001G032082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082P07.l.hi = N3.frac (135638615821) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135638615821 : Int) * 549755813888 = (135638615821 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082P07LogValue.hi) = q11EdgeS001G032082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082P07.a.lo = N3.frac (1617755391095) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1617755391095 : Int) * 1099511627776 = (1617755391095 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G032082P07AtanValue.lo = q11EdgeS001G032082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082P07.a.hi = N3.frac (1617755391097) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1617755391097 : Int) * 1099511627776 = (1617755391097 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G032082P07AtanValue.hi = q11EdgeS001G032082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082P07_exact : edge (q11EdgeS001G032082X - pinnedEdge 7) q11EdgeS001G032082Y = q11EdgeS001G032082P07 := by
  rw [q11EdgeS001G032082P07U_exact]
  exact q11EdgeS001G032082P07AtU_exact

end Li2Lean.P0.Q11Data
end
