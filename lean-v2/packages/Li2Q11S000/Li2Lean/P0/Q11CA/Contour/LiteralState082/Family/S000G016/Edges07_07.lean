/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082P07U : Rat := ((800747340711255481667 : Rat) / 625100109228940180625)
def q11EdgeS000G016082P07LogArgument : Rat := ((641524417910825721276148954261356173098889 : Rat) / 390750146558032944778747982554607625390625)
def q11EdgeS000G016082P07AtanArgument : Rat := ((800747340711255481667 : Rat) / 18113924331250000000)
theorem q11EdgeS000G016082P07U_exact : q11EdgeS000G016082X - pinnedEdge 7 = q11EdgeS000G016082P07U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (36 : Int) * 5000800873831521445000) * (625100109228940180625 : Int) = (800747340711255481667 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 7) = N3.frac (800747340711255481667) (625100109228940180625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P07U = N3.frac (800747340711255481667) (625100109228940180625) := rfl
  have hInt9 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800747340711255481667 : Int) * 625100109228940180625 = (800747340711255481667 : Int) * 625100109228940180625 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 7) = q11EdgeS000G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P07LogArgument_exact : q11EdgeS000G016082P07U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P07LogArgument := by
  have hBridge1 : q11EdgeS000G016082P07U = N3.frac (800747340711255481667) (625100109228940180625) := rfl
  have hInt2 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800747340711255481667 : Int) * (800747340711255481667 : Int) * (390750146558032944778747982554607625390625 : Int) = (641196303656147470516422391761356173098889 : Int) * 625100109228940180625 * 625100109228940180625 := rfl
  have hBridge6 : (q11EdgeS000G016082P07U * q11EdgeS000G016082P07U) = N3.frac (641196303656147470516422391761356173098889) (390750146558032944778747982554607625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07U ^ 2) = (q11EdgeS000G016082P07U * q11EdgeS000G016082P07U) := pow_two q11EdgeS000G016082P07U
  have hBridge8 : (q11EdgeS000G016082P07U ^ 2) = N3.frac (641196303656147470516422391761356173098889) (390750146558032944778747982554607625390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641196303656147470516422391761356173098889 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 390750146558032944778747982554607625390625) * (390750146558032944778747982554607625390625 : Int) = (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P07U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P07LogArgument = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := rfl
  have hInt23 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 = (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 := rfl
  have hBridge26 : ((q11EdgeS000G016082P07U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P07AtanArgument_exact : q11EdgeS000G016082P07U / q11EdgeS000G016082Y = q11EdgeS000G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P07U = N3.frac (800747340711255481667) (625100109228940180625) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800747340711255481667 : Int) * 1000160174766304289 * (18113924331250000000 : Int) = (800747340711255481667 : Int) * 625100109228940180625 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P07U / q11EdgeS000G016082Y) = N3.frac (800747340711255481667) (18113924331250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P07AtanArgument = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hInt10 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800747340711255481667 : Int) * 18113924331250000000 = (800747340711255481667 : Int) * 18113924331250000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P07U / q11EdgeS000G016082Y) = q11EdgeS000G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P07LogK : Int := 1
def q11EdgeS000G016082P07LogDown : Rat := ((56411011871 : Rat) / 68719476736)
def q11EdgeS000G016082P07LogUp : Rat := ((902576189937 : Rat) / 1099511627776)
def q11EdgeS000G016082P07LogY : Rat := ((-12308464865 : Rat) / 125130488607)
theorem q11EdgeS000G016082P07LogK_exact : logRed q11EdgeS000G016082P07LogArgument = q11EdgeS000G016082P07LogK := by
  have hBridge1 : q11EdgeS000G016082P07LogArgument = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := rfl
  have hInt2 : (390750146558032944778747982554607625390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19705292899344707110552092003127483286884 : Int) * 641524417910825721276148954261356173098889 + (-32351687308035281430379633188092697156643 : Int) * 390750146558032944778747982554607625390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P07LogArgument.num = (641524417910825721276148954261356173098889 : Int) ∧ q11EdgeS000G016082P07LogArgument.den = (390750146558032944778747982554607625390625 : Nat) := N3.canonical hInt2 (19705292899344707110552092003127483286884) (-32351687308035281430379633188092697156643) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641524417910825721276148954261356173098889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641524417910825721276148954261356173098889 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641524417910825721276148954261356173098889 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390750146558032944778747982554607625390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390750146558032944778747982554607625390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390750146558032944778747982554607625390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641524417910825721276148954261356173098889 : Int) * 1 * (390750146558032944778747982554607625390625 : Int) = (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P07LogArgument / pow2z (0 : Int)) = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390750146558032944778747982554607625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390750146558032944778747982554607625390624 rfl
  have hInt41 : (4 : Int) * 390750146558032944778747982554607625390625 < (641524417910825721276148954261356173098889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361572667500345384713454932565638017734166 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641524417910825721276148954261356173098889 : Int) - (Nat.log2 390750146558032944778747982554607625390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G016082P07LogDown_exact : rdn (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK) = q11EdgeS000G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogArgument = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := rfl
  have hInt10 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781500293116065889557495965109215250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641524417910825721276148954261356173098889 : Int) * 1 * (781500293116065889557495965109215250781250 : Int) = (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK) = N3.frac (641524417910825721276148954261356173098889) (781500293116065889557495965109215250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781500293116065889557495965109215250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902576189936 : Int) * 781500293116065889557495965109215250781250 ≤ (641524417910825721276148954261356173098889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616918386250535507575204444220094219640864 rfl
  have hInt18 : (641524417910825721276148954261356173098889 : Int) * 1099511627776 < ((902576189936 : Int)+1) * 781500293116065889557495965109215250781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164581906865530381982291520889121031140385 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK)) = N3.frac (902576189936) 1099511627776 := root129_rdn_cert (902576189936 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P07LogDown = N3.frac (56411011871) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902576189936 : Int) * 68719476736 = (56411011871 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK)) = q11EdgeS000G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P07LogUp_exact : rup (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK) = q11EdgeS000G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogArgument = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := rfl
  have hInt10 : (390750146558032944778747982554607625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781500293116065889557495965109215250781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641524417910825721276148954261356173098889 : Int) * 1 * (781500293116065889557495965109215250781250 : Int) = (641524417910825721276148954261356173098889 : Int) * 390750146558032944778747982554607625390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK) = N3.frac (641524417910825721276148954261356173098889) (781500293116065889557495965109215250781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781500293116065889557495965109215250781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902576189937 : Int)-1) * 781500293116065889557495965109215250781250 < (641524417910825721276148954261356173098889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616918386250535507575204444220094219640863 rfl
  have hInt18 : (641524417910825721276148954261356173098889 : Int) * 1099511627776 ≤ (902576189937 : Int) * 781500293116065889557495965109215250781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164581906865530381982291520889121031140386 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK)) = N3.frac (902576189937) 1099511627776 := root129_rup_cert (902576189937 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P07LogUp = N3.frac (902576189937) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902576189937 : Int) * 1099511627776 = (902576189937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P07LogArgument / pow2z q11EdgeS000G016082P07LogK)) = q11EdgeS000G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P07LogY_exact : logCoordinate q11EdgeS000G016082P07LogDown = q11EdgeS000G016082P07LogY := by
  have hBridge1 : q11EdgeS000G016082P07LogDown = N3.frac (56411011871) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((56411011871 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-12308464865 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P07LogDown - (1 : Rat)) = N3.frac (-12308464865) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((56411011871 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (125130488607 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P07LogDown + (1 : Rat)) = N3.frac (125130488607) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12308464865 : Int) * 68719476736 * (125130488607 : Int) = (-12308464865 : Int) * 68719476736 * (125130488607 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P07LogDown - (1 : Rat)) / (q11EdgeS000G016082P07LogDown + (1 : Rat))) = N3.frac (-12308464865) (125130488607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P07LogDown = ((q11EdgeS000G016082P07LogDown - (1 : Rat)) / (q11EdgeS000G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P07LogDown = N3.frac (-12308464865) (125130488607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt23 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12308464865 : Int) * 125130488607 = (-12308464865 : Int) * 125130488607 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P07LogDown = q11EdgeS000G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P07LogH0 : Rat := ((72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948 : Rat) / 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173)
def q11EdgeS000G016082P07LogH1 : Rat := ((1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119 : Rat) / 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477)
def q11EdgeS000G016082P07LogH2 : Rat := ((297634553703503848734283200495241697574423703191531325066737809841248 : Rat) / 1477881361027218899123291469912105046094970152861705797406274353756865)
def q11EdgeS000G016082P07LogH3 : Rat := ((2717233656659539127613367425571050817186832311 : Rat) / 18877448178865231928230642972772190776508323277)
def q11EdgeS000G016082P07LogH4 : Rat := ((19288612859476508890996 : Rat) / 172234030969292124804939)
def q11EdgeS000G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P07LogP1 : Rat := ((151498307332939468225 : Rat) / 15657639179026556800449)
def q11EdgeS000G016082P07LogP2 : Rat := ((22951737124745780649984279651945784650625 : Rat) / 245161664660587427639358999646392088006601601)
def q11EdgeS000G016082P07LogP3 : Rat := ((3477149324749572727018828641802596552284791619984454913890625 : Rat) / 3838652885784984153566990830940532587259662734705729343912400918849)
def q11EdgeS000G016082P07LogP4 : Rat := ((526782237043433714237766271385814703439338413817349216484821172469107853312890625 : Rat) / 60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201)
def q11EdgeS000G016082P07LogP5 : Rat := ((79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625 : Rat) / 941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249)
def q11EdgeS000G016082P07LogP6 : Rat := ((12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625 : Rat) / 14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801)
theorem q11EdgeS000G016082P07LogH6_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 6 0 = q11EdgeS000G016082P07LogH6 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P07LogH5_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 5 1 = q11EdgeS000G016082P07LogH5 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15657639179026556800449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH6)) = q11EdgeS000G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 5 0 q11EdgeS000G016082P07LogH6 q11EdgeS000G016082P07LogH5 q11EdgeS000G016082P07LogH6_exact hBridge32
theorem q11EdgeS000G016082P07LogH4_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 4 2 = q11EdgeS000G016082P07LogH4 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH4 = N3.frac (19288612859476508890996) (172234030969292124804939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (1 : Int) * (172234030969292124804939 : Int) = (151498307332939468225 : Int) * 15657639179026556800449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH5) = N3.frac (151498307332939468225) (172234030969292124804939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 172234030969292124804939 + (151498307332939468225 : Int) * 9) * (172234030969292124804939 : Int) = (19288612859476508890996 : Int) * 9 * 172234030969292124804939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH5)) = N3.frac (19288612859476508890996) (172234030969292124804939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19288612859476508890996 : Int) * 172234030969292124804939 = (19288612859476508890996 : Int) * 172234030969292124804939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH5)) = q11EdgeS000G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 4 1 q11EdgeS000G016082P07LogH5 q11EdgeS000G016082P07LogH4 q11EdgeS000G016082P07LogH5_exact hBridge32
theorem q11EdgeS000G016082P07LogH3_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 3 3 = q11EdgeS000G016082P07LogH3 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH3 = N3.frac (2717233656659539127613367425571050817186832311) (18877448178865231928230642972772190776508323277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH4 = N3.frac (19288612859476508890996) (172234030969292124804939) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172234030969292124804939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2696778311266461704032948996110312968072617611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (19288612859476508890996 : Int) * (2696778311266461704032948996110312968072617611 : Int) = (2922192199011060511488347065819692730602100 : Int) * 15657639179026556800449 * 172234030969292124804939 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH4) = N3.frac (2922192199011060511488347065819692730602100) (2696778311266461704032948996110312968072617611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2696778311266461704032948996110312968072617611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18877448178865231928230642972772190776508323277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2696778311266461704032948996110312968072617611 + (2922192199011060511488347065819692730602100 : Int) * 7) * (18877448178865231928230642972772190776508323277 : Int) = (2717233656659539127613367425571050817186832311 : Int) * 7 * 2696778311266461704032948996110312968072617611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH4)) = N3.frac (2717233656659539127613367425571050817186832311) (18877448178865231928230642972772190776508323277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18877448178865231928230642972772190776508323277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18877448178865231928230642972772190776508323277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2717233656659539127613367425571050817186832311 : Int) * 18877448178865231928230642972772190776508323277 = (2717233656659539127613367425571050817186832311 : Int) * 18877448178865231928230642972772190776508323277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH4)) = q11EdgeS000G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 3 2 q11EdgeS000G016082P07LogH4 q11EdgeS000G016082P07LogH3 q11EdgeS000G016082P07LogH4_exact hBridge32
theorem q11EdgeS000G016082P07LogH2_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 2 4 = q11EdgeS000G016082P07LogH2 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH2 = N3.frac (297634553703503848734283200495241697574423703191531325066737809841248) (1477881361027218899123291469912105046094970152861705797406274353756865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH3 = N3.frac (2717233656659539127613367425571050817186832311) (18877448178865231928230642972772190776508323277) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18877448178865231928230642972772190776508323277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295576272205443779824658293982421009218994030572341159481254870751373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (2717233656659539127613367425571050817186832311 : Int) * (295576272205443779824658293982421009218994030572341159481254870751373 : Int) = (411656299612013781924981302564137671085934523838033117096587817975 : Int) * 15657639179026556800449 * 18877448178865231928230642972772190776508323277 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH3) = N3.frac (411656299612013781924981302564137671085934523838033117096587817975) (295576272205443779824658293982421009218994030572341159481254870751373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295576272205443779824658293982421009218994030572341159481254870751373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1477881361027218899123291469912105046094970152861705797406274353756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295576272205443779824658293982421009218994030572341159481254870751373 + (411656299612013781924981302564137671085934523838033117096587817975 : Int) * 5) * (1477881361027218899123291469912105046094970152861705797406274353756865 : Int) = (297634553703503848734283200495241697574423703191531325066737809841248 : Int) * 5 * 295576272205443779824658293982421009218994030572341159481254870751373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH3)) = N3.frac (297634553703503848734283200495241697574423703191531325066737809841248) (1477881361027218899123291469912105046094970152861705797406274353756865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1477881361027218899123291469912105046094970152861705797406274353756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1477881361027218899123291469912105046094970152861705797406274353756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297634553703503848734283200495241697574423703191531325066737809841248 : Int) * 1477881361027218899123291469912105046094970152861705797406274353756865 = (297634553703503848734283200495241697574423703191531325066737809841248 : Int) * 1477881361027218899123291469912105046094970152861705797406274353756865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH3)) = q11EdgeS000G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 2 3 q11EdgeS000G016082P07LogH3 q11EdgeS000G016082P07LogH2 q11EdgeS000G016082P07LogH3_exact hBridge32
theorem q11EdgeS000G016082P07LogH1_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 1 5 = q11EdgeS000G016082P07LogH1 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH1 = N3.frac (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119) (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH2 = N3.frac (297634553703503848734283200495241697574423703191531325066737809841248) (1477881361027218899123291469912105046094970152861705797406274353756865) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1477881361027218899123291469912105046094970152861705797406274353756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (297634553703503848734283200495241697574423703191531325066737809841248 : Int) * (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) = (9018226217975140617331554690080753367553604993492478517300222978997261962236456158068960 : Int) * 15657639179026556800449 * 1477881361027218899123291469912105046094970152861705797406274353756865 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH2) = N3.frac (9018226217975140617331554690080753367553604993492478517300222978997261962236456158068960) (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 + (9018226217975140617331554690080753367553604993492478517300222978997261962236456158068960 : Int) * 3) * (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) = (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119 : Int) * 3 * 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH2)) = N3.frac (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119) (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119 : Int) * 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 = (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119 : Int) * 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH2)) = q11EdgeS000G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 1 4 q11EdgeS000G016082P07LogH2 q11EdgeS000G016082P07LogH1 q11EdgeS000G016082P07LogH2_exact hBridge32
theorem q11EdgeS000G016082P07LogH0_exact : hsum (q11EdgeS000G016082P07LogY ^ 2) 0 6 = q11EdgeS000G016082P07LogH0 := by
  have hBridge1 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt2 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge6 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge8 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P07LogH0 = N3.frac (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948) (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P07LogH1 = N3.frac (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119) (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477) := rfl
  have hInt19 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (151498307332939468225 : Int) * (1551693766242833415331611131269663044615201957097608060603438706243121269562709955975991119 : Int) * (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) = (235078979084863110686703343487475883797080846112494044278031254490885658197407971714802718208095177027182693775 : Int) * 15657639179026556800449 * 4628026620074574824142838729738746873742945056312346746258415449792372022801420499453766477 := rfl
  have hBridge23 : ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH1) = N3.frac (235078979084863110686703343487475883797080846112494044278031254490885658197407971714802718208095177027182693775) (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 + (235078979084863110686703343487475883797080846112494044278031254490885658197407971714802718208095177027182693775 : Int) * 1) * (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) = (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948 : Int) * 1 * 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH1)) = N3.frac (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948) (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948 : Int) * 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 = (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948 : Int) * 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P07LogY ^ 2) * q11EdgeS000G016082P07LogH1)) = q11EdgeS000G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 0 5 q11EdgeS000G016082P07LogH1 q11EdgeS000G016082P07LogH0 q11EdgeS000G016082P07LogH1_exact hBridge32
theorem q11EdgeS000G016082P07LogP0_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P07LogP0 := by
  have hBridge1 : q11EdgeS000G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P07LogP1_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P07LogP1 := by
  have hBridge1 : q11EdgeS000G016082P07LogP1 = N3.frac (151498307332939468225) (15657639179026556800449) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (151498307332939468225 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 1 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP0 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151498307332939468225 : Int) * 15657639179026556800449 = (151498307332939468225 : Int) * 15657639179026556800449 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP0 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 0 q11EdgeS000G016082P07LogP0 q11EdgeS000G016082P07LogP1 q11EdgeS000G016082P07LogP0_exact hBridge19
theorem q11EdgeS000G016082P07LogP2_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P07LogP2 := by
  have hBridge1 : q11EdgeS000G016082P07LogP2 = N3.frac (22951737124745780649984279651945784650625) (245161664660587427639358999646392088006601601) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP1 = N3.frac (151498307332939468225) (15657639179026556800449) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (245161664660587427639358999646392088006601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (151498307332939468225 : Int) * (151498307332939468225 : Int) * (245161664660587427639358999646392088006601601 : Int) = (22951737124745780649984279651945784650625 : Int) * 15657639179026556800449 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP1 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (22951737124745780649984279651945784650625) (245161664660587427639358999646392088006601601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (245161664660587427639358999646392088006601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (245161664660587427639358999646392088006601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22951737124745780649984279651945784650625 : Int) * 245161664660587427639358999646392088006601601 = (22951737124745780649984279651945784650625 : Int) * 245161664660587427639358999646392088006601601 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP1 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 1 q11EdgeS000G016082P07LogP1 q11EdgeS000G016082P07LogP2 q11EdgeS000G016082P07LogP1_exact hBridge19
theorem q11EdgeS000G016082P07LogP3_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P07LogP3 := by
  have hBridge1 : q11EdgeS000G016082P07LogP3 = N3.frac (3477149324749572727018828641802596552284791619984454913890625) (3838652885784984153566990830940532587259662734705729343912400918849) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP2 = N3.frac (22951737124745780649984279651945784650625) (245161664660587427639358999646392088006601601) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (245161664660587427639358999646392088006601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3838652885784984153566990830940532587259662734705729343912400918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22951737124745780649984279651945784650625 : Int) * (151498307332939468225 : Int) * (3838652885784984153566990830940532587259662734705729343912400918849 : Int) = (3477149324749572727018828641802596552284791619984454913890625 : Int) * 245161664660587427639358999646392088006601601 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP2 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (3477149324749572727018828641802596552284791619984454913890625) (3838652885784984153566990830940532587259662734705729343912400918849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3838652885784984153566990830940532587259662734705729343912400918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3838652885784984153566990830940532587259662734705729343912400918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3477149324749572727018828641802596552284791619984454913890625 : Int) * 3838652885784984153566990830940532587259662734705729343912400918849 = (3477149324749572727018828641802596552284791619984454913890625 : Int) * 3838652885784984153566990830940532587259662734705729343912400918849 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP2 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 2 q11EdgeS000G016082P07LogP2 q11EdgeS000G016082P07LogP3 q11EdgeS000G016082P07LogP2_exact hBridge19
theorem q11EdgeS000G016082P07LogP4_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P07LogP4 := by
  have hBridge1 : q11EdgeS000G016082P07LogP4 = N3.frac (526782237043433714237766271385814703439338413817349216484821172469107853312890625) (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP3 = N3.frac (3477149324749572727018828641802596552284791619984454913890625) (3838652885784984153566990830940532587259662734705729343912400918849) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (3838652885784984153566990830940532587259662734705729343912400918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3477149324749572727018828641802596552284791619984454913890625 : Int) * (151498307332939468225 : Int) * (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 : Int) = (526782237043433714237766271385814703439338413817349216484821172469107853312890625 : Int) * 3838652885784984153566990830940532587259662734705729343912400918849 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP3 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (526782237043433714237766271385814703439338413817349216484821172469107853312890625) (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (526782237043433714237766271385814703439338413817349216484821172469107853312890625 : Int) * 60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 = (526782237043433714237766271385814703439338413817349216484821172469107853312890625 : Int) * 60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP3 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 3 q11EdgeS000G016082P07LogP3 q11EdgeS000G016082P07LogP4 q11EdgeS000G016082P07LogP3_exact hBridge19
theorem q11EdgeS000G016082P07LogP5_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P07LogP5 := by
  have hBridge1 : q11EdgeS000G016082P07LogP5 = N3.frac (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625) (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP4 = N3.frac (526782237043433714237766271385814703439338413817349216484821172469107853312890625) (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (526782237043433714237766271385814703439338413817349216484821172469107853312890625 : Int) * (151498307332939468225 : Int) * (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 : Int) = (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625 : Int) * 60104241819150322391465438048555154204453831900160347354005395451848987309109357135763201 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP4 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625) (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625 : Int) * 941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 = (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625 : Int) * 941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP4 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 4 q11EdgeS000G016082P07LogP4 q11EdgeS000G016082P07LogP5 q11EdgeS000G016082P07LogP4_exact hBridge19
theorem q11EdgeS000G016082P07LogP6_exact : (q11EdgeS000G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P07LogP6 := by
  have hBridge1 : q11EdgeS000G016082P07LogP6 = N3.frac (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625) (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801) := rfl
  have hBridge2 : q11EdgeS000G016082P07LogP5 = N3.frac (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625) (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249) := rfl
  have hBridge3 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hInt4 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge8 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge10 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge9.trans hBridge8
  have hInt11 : (941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79806617245139491045360102623011984993801028064873223567390139242401614523393049885836984225087890625 : Int) * (151498307332939468225 : Int) * (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 : Int) = (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625 : Int) * 941090531533214496723219833871938650912978745859608774873129811240041958130468539628479868721425116530274477249 * 15657639179026556800449 := rfl
  have hBridge15 : (q11EdgeS000G016082P07LogP5 * (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625) (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625 : Int) * 14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 = (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625 : Int) * 14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 := rfl
  have hBridge19 : (q11EdgeS000G016082P07LogP5 * (q11EdgeS000G016082P07LogY ^ 2)) = q11EdgeS000G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07LogY ^ 2) 5 q11EdgeS000G016082P07LogP5 q11EdgeS000G016082P07LogP6 q11EdgeS000G016082P07LogP5_exact hBridge19
def q11EdgeS000G016082P07LogPositive : QI := ⟨((545114668361 : Rat) / 1099511627776), ((136278667091 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082P07LogPositive_exact : logPos q11EdgeS000G016082P07LogArgument q11EdgeS000G016082P07LogK = q11EdgeS000G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P07LogArgument q11EdgeS000G016082P07LogK q11EdgeS000G016082P07LogDown q11EdgeS000G016082P07LogUp q11EdgeS000G016082P07LogY q11EdgeS000G016082P07LogH0 q11EdgeS000G016082P07LogP6 q11EdgeS000G016082P07LogPositive
    q11EdgeS000G016082P07LogDown_exact q11EdgeS000G016082P07LogUp_exact q11EdgeS000G016082P07LogY_exact q11EdgeS000G016082P07LogH0_exact q11EdgeS000G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07LogDown = N3.frac (56411011871) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G016082P07LogUp = N3.frac (902576189937) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P07LogY = N3.frac (-12308464865) (125130488607) := rfl
  have hBridge7 : q11EdgeS000G016082P07LogH0 = N3.frac (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948) (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173) := rfl
  have hBridge8 : q11EdgeS000G016082P07LogP6 = N3.frac (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625) (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (56411011871 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56411011870 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (125130488607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125130488606 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12308464865 : Int) * 1 < (0 : Int) * 125130488607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12308464864 rfl
  have hBridge16 : q11EdgeS000G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P07LogY) = N3.frac (12308464865) (125130488607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12308464865) (125130488607))
  have hInt18 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12308464865 : Int) * (72699049907142379358374630551626752004096444277302369709509026719974116434243485523107752609757829149858317441948 : Int) * (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) = (-894813701500943488885055383652053445636489420458606534550732111783147605840305024416307918606316296249703919962233635157020 : Int) * 125130488607 * 72463970928057516247687927208139276120299363431189875665230995465483230776046077551392949891549733972831134748173 := rfl
  have hBridge22 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0) = N3.frac (-894813701500943488885055383652053445636489420458606534550732111783147605840305024416307918606316296249703919962233635157020) (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-894813701500943488885055383652053445636489420458606534550732111783147605840305024416307918606316296249703919962233635157020 : Int) * (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) = (-1789627403001886977770110767304106891272978840917213069101464223566295211680610048832615837212632592499407839924467270314040 : Int) * 1 * 9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) = N3.frac (-1789627403001886977770110767304106891272978840917213069101464223566295211680610048832615837212632592499407839924467270314040) (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1843829780219471645420667290826534200067291411213429924087264602706857278668943535030961531442933658905815123986058975610257164794414276188162207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12308464865 : Int) * (12090567426606409578646572367321916888207299178325573745469298360286517624834556864570765239737984842827147883574462890625 : Int) * (1843829780219471645420667290826534200067291411213429924087264602706857278668943535030961531442933658905815123986058975610257164794414276188162207 : Int) = (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 125130488607 * 14735255977545386597154624909268130402732356136538760635283680002028470610916676631234258562819148529769914798188277609130499483484801 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) = N3.frac (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625) (1843829780219471645420667290826534200067291411213429924087264602706857278668943535030961531442933658905815123986058975610257164794414276188162207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (125130488607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12308464865 : Int) * (-12308464865 : Int) * (15657639179026556800449 : Int) = (151498307332939468225 : Int) * 125130488607 * 125130488607 := rfl
  have hBridge37 : (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) = N3.frac (151498307332939468225) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P07LogY ^ 2) = (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogY) := pow_two q11EdgeS000G016082P07LogY
  have hBridge39 : (q11EdgeS000G016082P07LogY ^ 2) = N3.frac (151498307332939468225) (15657639179026556800449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15657639179026556800449 - (151498307332939468225 : Int) * 1) * (15657639179026556800449 : Int) = (15506140871693617332224 : Int) * 1 * 15657639179026556800449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2)) = N3.frac (15506140871693617332224) (15657639179026556800449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1843829780219471645420667290826534200067291411213429924087264602706857278668943535030961531442933658905815123986058975610257164794414276188162207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15657639179026556800449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1825989473164274689807834723687153386441310055909663617782776247189339040778622290900737269047276372357193429768776866475899744963445896387756032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15506140871693617332224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 15657639179026556800449 * (1825989473164274689807834723687153386441310055909663617782776247189339040778622290900737269047276372357193429768776866475899744963445896387756032 : Int) = (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 1843829780219471645420667290826534200067291411213429924087264602706857278668943535030961531442933658905815123986058975610257164794414276188162207 * (15506140871693617332224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))) = N3.frac (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625) (1825989473164274689807834723687153386441310055909663617782776247189339040778622290900737269047276372357193429768776866475899744963445896387756032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1825989473164274689807834723687153386441310055909663617782776247189339040778622290900737269047276372357193429768776866475899744963445896387756032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * (912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 : Int) = (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 1 * 1825989473164274689807834723687153386441310055909663617782776247189339040778622290900737269047276372357193429768776866475899744963445896387756032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2)))) = N3.frac (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625) (912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902576189937 : Int) * 68719476736 - (56411011871 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902576189936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (56411011871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (902576189936 : Int) = (1 : Int) * 1099511627776 * (56411011871 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) / q11EdgeS000G016082P07LogDown) = N3.frac (1) (902576189936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1789627403001886977770110767304106891272978840917213069101464223566295211680610048832615837212632592499407839924467270314040 : Int) * 912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 - (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011) * (70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232 : Int) = (-13875107309406691027510817574228284238699732694742698279549597537044613068716160367113853101817022025993297044690735553941721462220972767325890605 : Int) * 9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 * 912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) = N3.frac (-13875107309406691027510817574228284238699732694742698279549597537044613068716160367113853101817022025993297044690735553941721462220972767325890605) (70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13875107309406691027510817574228284238699732694742698279549597537044613068716160367113853101817022025993297044690735553941721462220972767325890605 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232) * (33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000 : Int) = (16619468550800156753468101995626019546463234550728660222508205552817264871782609518152468863421283371122501810534880913951644770884778359918062458883558872708847 : Int) * 70300594716824575557601636861955405377990437152522049284636885516789553069976958199678384858320140335751947046097909359322140181092667010928607232 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogK : Rat) * L2.lo)) = N3.frac (16619468550800156753468101995626019546463234550728660222508205552817264871782609518152468863421283371122501810534880913951644770884778359918062458883558872708847) (33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1789627403001886977770110767304106891272978840917213069101464223566295211680610048832615837212632592499407839924467270314040 : Int) * 912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 + (148816324368298458482570790235861688162949674772963693977075311803788713518479394605413827259478288243840496993135387100504150390625 : Int) * 9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011) * (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) = (-4625035769794591104519366537207322779001136664921868009878187042724047823566125635077335758349262765531779129433728039134926204202498376055244785 : Int) * 9067452088631280253472031565609517008240346657255857165381933624116918070371585475551613973384685872461227154141143390565011 * 912994736582137344903917361843576693220655027954831808891388123594669520389311145450368634523638186178596714884388433237949872481722948193878016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) = N3.frac (-4625035769794591104519366537207322779001136664921868009878187042724047823566125635077335758349262765531779129433728039134926204202498376055244785) (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902576189936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4625035769794591104519366537207322779001136664921868009878187042724047823566125635077335758349262765531779129433728039134926204202498376055244785 : Int) * 902576189936 + (1 : Int) * 23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744) * (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) = (-4625035769768628164400221042479807468317821629017369308944442490970872711389575688415630834225820905814643235934091907364883962982149524583991281 : Int) * 23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 * 902576189936 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) / q11EdgeS000G016082P07LogDown)) = N3.frac (-4625035769768628164400221042479807468317821629017369308944442490970872711389575688415630834225820905814643235934091907364883962982149524583991281) (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4625035769768628164400221042479807468317821629017369308944442490970872711389575688415630834225820905814643235934091907364883962982149524583991281 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744) * (11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000 : Int) = (5539822850282741684950127931886797675006919655653994401462521361158108654693081109300650999398423438241536241962691394589478374301779557862619308464315084462171 : Int) * 23433531572274858519200545620651801792663479050840683094878961838929851023325652733226128286106713445250649015365969786440713393697555670309535744 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) / q11EdgeS000G016082P07LogDown)) + ((q11EdgeS000G016082P07LogK : Rat) * L2.hi)) = N3.frac (5539822850282741684950127931886797675006919655653994401462521361158108654693081109300650999398423438241536241962691394589478374301779557862619308464315084462171) (11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545114668361 : Int) * 33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000 ≤ (16619468550800156753468101995626019546463234550728660222508205552817264871782609518152468863421283371122501810534880913951644770884778359918062458883558872708847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31702761055066499436245265245169591050836168918680649241918056936826035767309979779077349854380493786359956055144389518113218999242813156922887776031947486134272 rfl
  have hInt115 : (16619468550800156753468101995626019546463234550728660222508205552817264871782609518152468863421283371122501810534880913951644770884778359918062458883558872708847 : Int) * 1099511627776 < ((545114668361 : Int)+1) * 33521935804760253695298021727540686310763567520390534059828226812739159140575865840758507184181280296207402728127436332379407969042142396416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819174749693754259052756482371095259927398601709884817910169875913123373265886061681157329800786509847446672983046814266188969799329239493112223968052513865727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogK : Rat) * L2.lo))) = N3.frac (545114668361) 1099511627776 := root129_rdn_cert (545114668361 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545114668364 : Int)-1) * 11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000 < (5539822850282741684950127931886797675006919655653994401462521361158108654693081109300650999398423438241536241962691394589478374301779557862619308464315084462171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5836848580935334948860845983731773924958048099207743606572814576898710629736615966397895235780538852373642884892215366404241387940161970270533325952561704861695 rfl
  have hInt119 : (5539822850282741684950127931886797675006919655653994401462521361158108654693081109300650999398423438241536241962691394589478374301779557862619308464315084462171 : Int) * 1099511627776 ≤ (545114668364 : Int) * 11173978601586751231766007242513562103587855840130178019942742270913053046858621946919502394727093432069134242709145444126469323014047465472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5337130020651416282905161258781788178629807740922434413369927694014342417122005980521607158946554579695491357816930077722227935073885495201466674047438295138304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) / q11EdgeS000G016082P07LogDown)) + ((q11EdgeS000G016082P07LogK : Rat) * L2.hi))) = N3.frac (545114668364) 1099511627776 := root129_rup_cert (545114668364 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P07LogPositive.lo = N3.frac (545114668361) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082P07LogPositive.hi = N3.frac (136278667091) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545114668361 : Int) * 1099511627776 = (545114668361 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogK : Rat) * L2.lo))) = q11EdgeS000G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545114668364 : Int) * 274877906944 = (136278667091 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P07LogY * q11EdgeS000G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P07LogY) * q11EdgeS000G016082P07LogP6) / ((1 : Rat) - (q11EdgeS000G016082P07LogY ^ 2))))) + ((q11EdgeS000G016082P07LogUp - q11EdgeS000G016082P07LogDown) / q11EdgeS000G016082P07LogDown)) + ((q11EdgeS000G016082P07LogK : Rat) * L2.hi))) = q11EdgeS000G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P07LogValue : QI := ⟨((545114668361 : Rat) / 1099511627776), ((136278667091 : Rat) / 274877906944)⟩
theorem q11EdgeS000G016082P07LogValue_exact : logI q11EdgeS000G016082P07LogArgument = q11EdgeS000G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P07LogArgument q11EdgeS000G016082P07LogK q11EdgeS000G016082P07LogPositive q11EdgeS000G016082P07LogValue q11EdgeS000G016082P07LogK_exact q11EdgeS000G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07LogArgument = N3.frac (641524417910825721276148954261356173098889) (390750146558032944778747982554607625390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390750146558032944778747982554607625390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390750146558032944778747982554607625390624 rfl
  have hInt7 : (0 : Int) * 390750146558032944778747982554607625390625 < (641524417910825721276148954261356173098889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641524417910825721276148954261356173098888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P07LogPositive.lo = N3.frac (545114668361) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082P07LogPositive.hi = N3.frac (136278667091) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G016082P07LogValue.lo = N3.frac (545114668361) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082P07LogValue.hi = N3.frac (136278667091) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (545114668361 : Int) * 1099511627776 = (545114668361 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082P07LogPositive.lo = q11EdgeS000G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136278667091 : Int) * 274877906944 = (136278667091 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G016082P07LogPositive.hi = q11EdgeS000G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P07AtanMagnitude : Rat := ((800747340711255481667 : Rat) / 18113924331250000000)
def q11EdgeS000G016082P07AtanReduced : Rat := ((18113924331250000000 : Rat) / 800747340711255481667)
def q11EdgeS000G016082P07AtanRatio : Rat := ((18113924331250000000 : Rat) / 800747340711255481667)
def q11EdgeS000G016082P07AtanDown : Rat := ((24872352881 : Rat) / 1099511627776)
def q11EdgeS000G016082P07AtanUp : Rat := ((12436176441 : Rat) / 549755813888)
def q11EdgeS000G016082P07AtanIndex : Nat := 0
theorem q11EdgeS000G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P07AtanArgument = q11EdgeS000G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P07AtanArgument = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18113924331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18113924331249999999 rfl
  have hInt5 : (0 : Int) * 18113924331250000000 ≤ (800747340711255481667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800747340711255481667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P07AtanMagnitude = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hInt8 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800747340711255481667 : Int) * 18113924331250000000 = (800747340711255481667 : Int) * 18113924331250000000 := rfl
  have hBridge11 : q11EdgeS000G016082P07AtanArgument = q11EdgeS000G016082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P07AtanMagnitude = q11EdgeS000G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P07AtanMagnitude = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18113924331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18113924331249999999 rfl
  have hInt5 : (1 : Int) * 18113924331250000000 < (800747340711255481667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782633416380005481666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18113924331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18113924331250000000 * (800747340711255481667 : Int) = (18113924331250000000 : Int) * 1 * (800747340711255481667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P07AtanMagnitude) = N3.frac (18113924331250000000) (800747340711255481667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P07AtanReduced = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hInt14 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18113924331250000000 : Int) * 800747340711255481667 = (18113924331250000000 : Int) * 800747340711255481667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P07AtanMagnitude) = q11EdgeS000G016082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P07AtanIndex_exact : atIdx q11EdgeS000G016082P07AtanReduced = q11EdgeS000G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P07AtanReduced = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800747340711255481667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800747340711255481666 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (18113924331250000000 : Int) * 8 < (1 : Int) * 800747340711255481667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 655835946061255481666 rfl
  have hBridge13 : q11EdgeS000G016082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P07AtanIndex]
theorem q11EdgeS000G016082P07AtanRatio_exact : (q11EdgeS000G016082P07AtanReduced - (q11EdgeS000G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P07AtanReduced * ((q11EdgeS000G016082P07AtanIndex : Rat) / 4)) = q11EdgeS000G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P07AtanReduced = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18113924331250000000 : Int) * 1 - (0 : Int) * 800747340711255481667) * (800747340711255481667 : Int) = (18113924331250000000 : Int) * 800747340711255481667 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P07AtanReduced - ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (18113924331250000000) (800747340711255481667) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18113924331250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800747340711255481667 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P07AtanReduced * ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P07AtanReduced * ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (18113924331250000000 : Int) * 1 * (800747340711255481667 : Int) = (18113924331250000000 : Int) * 800747340711255481667 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P07AtanReduced - ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P07AtanReduced * ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18113924331250000000) (800747340711255481667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P07AtanRatio = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hInt35 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800747340711255481667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18113924331250000000 : Int) * 800747340711255481667 = (18113924331250000000 : Int) * 800747340711255481667 := rfl
  have hBridge38 : ((q11EdgeS000G016082P07AtanReduced - ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P07AtanReduced * ((q11EdgeS000G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P07AtanDown_exact : rdn q11EdgeS000G016082P07AtanRatio = q11EdgeS000G016082P07AtanDown := by
  have hBridge1 : q11EdgeS000G016082P07AtanRatio = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hInt2 : 0 < (800747340711255481667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24872352881 : Int) * 800747340711255481667 ≤ (18113924331250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171295856232749867373 rfl
  have hInt4 : (18113924331250000000 : Int) * 1099511627776 < ((24872352881 : Int)+1) * 800747340711255481667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629451484478505614293 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P07AtanRatio) = N3.frac (24872352881) 1099511627776 := root129_rdn_cert (24872352881 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24872352881 : Int) * 1099511627776 = (24872352881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P07AtanRatio) = q11EdgeS000G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P07AtanUp_exact : rup q11EdgeS000G016082P07AtanRatio = q11EdgeS000G016082P07AtanUp := by
  have hBridge1 : q11EdgeS000G016082P07AtanRatio = N3.frac (18113924331250000000) (800747340711255481667) := rfl
  have hInt2 : 0 < (800747340711255481667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24872352882 : Int)-1) * 800747340711255481667 < (18113924331250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171295856232749867372 rfl
  have hInt4 : (18113924331250000000 : Int) * 1099511627776 ≤ (24872352882 : Int) * 800747340711255481667 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 629451484478505614294 rfl
  have hBridge5 : (rup q11EdgeS000G016082P07AtanRatio) = N3.frac (24872352882) 1099511627776 := root129_rup_cert (24872352882 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P07AtanUp = N3.frac (12436176441) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24872352882 : Int) * 549755813888 = (12436176441 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P07AtanRatio) = q11EdgeS000G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P07AtanH0 : Rat := ((8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082P07AtanH1 : Rat := ((2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082P07AtanH2 : Rat := ((1223977647359104408963378006447348100317123530858000457676972358772786865893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082P07AtanH3 : Rat := ((144631099250753921079110525534313209387324416923775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082P07AtanH4 : Rat := ((13292616310320388020766487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P07AtanP1 : Rat := ((618633937836989000161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P07AtanP2 : Rat := ((382707949043699570491136714104510458025921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P07AtanP3 : Rat := ((236756125558421593961893968653558392156941871004460775611173281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P07AtanP4 : Rat := ((146465374261234946991597361528182964756676985585905234985833969363975795164307898241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P07AtanP5 : Rat := ((90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P07AtanP6 : Rat := ((56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P07AtanH6_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 6 0 = q11EdgeS000G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P07AtanH5_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 5 1 = q11EdgeS000G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-618633937836989000161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH6)) = q11EdgeS000G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 5 0 q11EdgeS000G016082P07AtanH6 q11EdgeS000G016082P07AtanH5 q11EdgeS000G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10c6f91f88075190 : q11EdgeS000G016082P07AtanH4 = N3.frac (13292616310320388020766487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanH4_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 4 2 = q11EdgeS000G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH4 = N3.frac (13292616310320388020766487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10c6f91f88075190
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-618633937836989000161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-618633937836989000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH5) = N3.frac (-618633937836989000161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-618633937836989000161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292616310320388020766487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH5)) = N3.frac (13292616310320388020766487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292616310320388020766487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292616310320388020766487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH5)) = q11EdgeS000G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 4 1 q11EdgeS000G016082P07AtanH5 q11EdgeS000G016082P07AtanH4 q11EdgeS000G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a534e75cb145c053 : q11EdgeS000G016082P07AtanH3 = N3.frac (144631099250753921079110525534313209387324416923775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanH3_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 3 3 = q11EdgeS000G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH3 = N3.frac (144631099250753921079110525534313209387324416923775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a534e75cb145c053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH4 = N3.frac (13292616310320388020766487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10c6f91f88075190
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-618633937836989000161 : Int) * (13292616310320388020766487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8223263572209689007753272085544222658986404407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH4) = N3.frac (-8223263572209689007753272085544222658986404407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8223263572209689007753272085544222658986404407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144631099250753921079110525534313209387324416923775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH4)) = N3.frac (144631099250753921079110525534313209387324416923775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144631099250753921079110525534313209387324416923775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144631099250753921079110525534313209387324416923775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH4)) = q11EdgeS000G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 3 2 q11EdgeS000G016082P07AtanH4 q11EdgeS000G016082P07AtanH3 q11EdgeS000G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b327c4dab6fbce72 : q11EdgeS000G016082P07AtanH2 = N3.frac (1223977647359104408963378006447348100317123530858000457676972358772786865893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanH2_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 2 4 = q11EdgeS000G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH2 = N3.frac (1223977647359104408963378006447348100317123530858000457676972358772786865893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b327c4dab6fbce72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH3 = N3.frac (144631099250753921079110525534313209387324416923775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a534e75cb145c053
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-618633937836989000161 : Int) * (144631099250753921079110525534313209387324416923775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-89473706463186287569432313498886230264561935360696060260147744599727775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH3) = N3.frac (-89473706463186287569432313498886230264561935360696060260147744599727775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-89473706463186287569432313498886230264561935360696060260147744599727775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223977647359104408963378006447348100317123530858000457676972358772786865893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH3)) = N3.frac (1223977647359104408963378006447348100317123530858000457676972358772786865893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223977647359104408963378006447348100317123530858000457676972358772786865893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223977647359104408963378006447348100317123530858000457676972358772786865893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH3)) = q11EdgeS000G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 2 3 q11EdgeS000G016082P07AtanH3 q11EdgeS000G016082P07AtanH2 q11EdgeS000G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d77a8afed608591a : q11EdgeS000G016082P07AtanH1 = N3.frac (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanH1_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 1 5 = q11EdgeS000G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH1 = N3.frac (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d77a8afed608591a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH2 = N3.frac (1223977647359104408963378006447348100317123530858000457676972358772786865893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b327c4dab6fbce72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-618633937836989000161 : Int) * (1223977647359104408963378006447348100317123530858000457676972358772786865893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-757194111810216240593582466326398942590116376584377762200871118086515118592146266600334862408773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH2) = N3.frac (-757194111810216240593582466326398942590116376584377762200871118086515118592146266600334862408773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-757194111810216240593582466326398942590116376584377762200871118086515118592146266600334862408773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH2)) = N3.frac (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH2)) = q11EdgeS000G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 1 4 q11EdgeS000G016082P07AtanH2 q11EdgeS000G016082P07AtanH1 q11EdgeS000G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2c2fdafbf4308749 : q11EdgeS000G016082P07AtanH0 = N3.frac (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanH0_exact : hsum (-q11EdgeS000G016082P07AtanDown ^ 2) 0 6 = q11EdgeS000G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge8 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (-618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P07AtanH0 = N3.frac (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c2fdafbf4308749
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P07AtanH1 = N3.frac (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d77a8afed608591a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-618633937836989000161 : Int) * (2466307832376840928925656488159506293423533606945349571526632185916577268158047689009920875549336507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1525741726261493698194351326852936950202045511336362632659553672765193776639235653116864100649743422698998933620866177627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH1) = N3.frac (-1525741726261493698194351326852936950202045511336362632659553672765193776639235653116864100649743422698998933620866177627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1525741726261493698194351326852936950202045511336362632659553672765193776639235653116864100649743422698998933620866177627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH1)) = N3.frac (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P07AtanDown ^ 2)) * q11EdgeS000G016082P07AtanH1)) = q11EdgeS000G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P07AtanDown ^ 2) 0 5 q11EdgeS000G016082P07AtanH1 q11EdgeS000G016082P07AtanH0 q11EdgeS000G016082P07AtanH1_exact hBridge33
theorem q11EdgeS000G016082P07AtanP0_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a2ca7b203654443a : q11EdgeS000G016082P07AtanP1 = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP1_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP1 = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2ca7b203654443a
  have hBridge2 : q11EdgeS000G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP0 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (618633937836989000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (618633937836989000161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP0 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 0 q11EdgeS000G016082P07AtanP0 q11EdgeS000G016082P07AtanP1 q11EdgeS000G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9b8982a604339cfc : q11EdgeS000G016082P07AtanP2 = N3.frac (382707949043699570491136714104510458025921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP2_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP2 = N3.frac (382707949043699570491136714104510458025921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b8982a604339cfc
  have hBridge2 : q11EdgeS000G016082P07AtanP1 = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a2ca7b203654443a
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (618633937836989000161 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (382707949043699570491136714104510458025921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP1 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (382707949043699570491136714104510458025921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382707949043699570491136714104510458025921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (382707949043699570491136714104510458025921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP1 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 1 q11EdgeS000G016082P07AtanP1 q11EdgeS000G016082P07AtanP2 q11EdgeS000G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d50600d90a381d5c : q11EdgeS000G016082P07AtanP3 = N3.frac (236756125558421593961893968653558392156941871004460775611173281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP3_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP3 = N3.frac (236756125558421593961893968653558392156941871004460775611173281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d50600d90a381d5c
  have hBridge2 : q11EdgeS000G016082P07AtanP2 = N3.frac (382707949043699570491136714104510458025921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9b8982a604339cfc
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382707949043699570491136714104510458025921 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (236756125558421593961893968653558392156941871004460775611173281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP2 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (236756125558421593961893968653558392156941871004460775611173281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (236756125558421593961893968653558392156941871004460775611173281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (236756125558421593961893968653558392156941871004460775611173281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP2 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 2 q11EdgeS000G016082P07AtanP2 q11EdgeS000G016082P07AtanP3 q11EdgeS000G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7c4179425dc8469d : q11EdgeS000G016082P07AtanP4 = N3.frac (146465374261234946991597361528182964756676985585905234985833969363975795164307898241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP4_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP4 = N3.frac (146465374261234946991597361528182964756676985585905234985833969363975795164307898241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c4179425dc8469d
  have hBridge2 : q11EdgeS000G016082P07AtanP3 = N3.frac (236756125558421593961893968653558392156941871004460775611173281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d50600d90a381d5c
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (236756125558421593961893968653558392156941871004460775611173281 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (146465374261234946991597361528182964756676985585905234985833969363975795164307898241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP3 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (146465374261234946991597361528182964756676985585905234985833969363975795164307898241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146465374261234946991597361528182964756676985585905234985833969363975795164307898241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (146465374261234946991597361528182964756676985585905234985833969363975795164307898241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP3 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 3 q11EdgeS000G016082P07AtanP3 q11EdgeS000G016082P07AtanP4 q11EdgeS000G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0744f1f83d500ac0 : q11EdgeS000G016082P07AtanP5 = N3.frac (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP5_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP5 = N3.frac (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0744f1f83d500ac0
  have hBridge2 : q11EdgeS000G016082P07AtanP4 = N3.frac (146465374261234946991597361528182964756676985585905234985833969363975795164307898241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c4179425dc8469d
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (146465374261234946991597361528182964756676985585905234985833969363975795164307898241 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP4 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP4 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 4 q11EdgeS000G016082P07AtanP4 q11EdgeS000G016082P07AtanP5 q11EdgeS000G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_23031b2bb549ad8b : q11EdgeS000G016082P07AtanP6 = N3.frac (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanP6_exact : (q11EdgeS000G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P07AtanP6 = N3.frac (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23031b2bb549ad8b
  have hBridge2 : q11EdgeS000G016082P07AtanP5 = N3.frac (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0744f1f83d500ac0
  have hBridge3 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24872352881 : Int) * (24872352881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (618633937836989000161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P07AtanDown ^ 2) = (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanDown) := pow_two q11EdgeS000G016082P07AtanDown
  have hBridge10 : (q11EdgeS000G016082P07AtanDown ^ 2) = N3.frac (618633937836989000161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90608451235996148900515883984601074437514837325064578042582839100862663151905362855404211279289920616801 : Int) * (618633937836989000161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P07AtanP5 * (q11EdgeS000G016082P07AtanDown ^ 2)) = N3.frac (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P07AtanP5 * (q11EdgeS000G016082P07AtanDown ^ 2)) = q11EdgeS000G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P07AtanDown ^ 2) 5 q11EdgeS000G016082P07AtanP5 q11EdgeS000G016082P07AtanP6 q11EdgeS000G016082P07AtanP5_exact hBridge19
def q11EdgeS000G016082P07AtanSeries : QI := ⟨((3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Rat) / (45045 * 2 ^ 520)), ((3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P07AtanShifted : QI := ⟨((3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Rat) / (45045 * 2 ^ 520)), ((3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P07AtanPositive : QI := ⟨((4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082P07AtanValue : QI := ⟨((1702240714571 : Rat) / 1099511627776), ((1702240714573 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_529a531ca5807e65 : q11EdgeS000G016082P07AtanSeries.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_497f32968afb8c63 : q11EdgeS000G016082P07AtanSeries.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanSeries_exact : atser q11EdgeS000G016082P07AtanRatio = q11EdgeS000G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P07AtanRatio q11EdgeS000G016082P07AtanDown q11EdgeS000G016082P07AtanUp q11EdgeS000G016082P07AtanH0 q11EdgeS000G016082P07AtanP6 q11EdgeS000G016082P07AtanSeries
    q11EdgeS000G016082P07AtanDown_exact q11EdgeS000G016082P07AtanUp_exact q11EdgeS000G016082P07AtanH0_exact q11EdgeS000G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07AtanDown = N3.frac (24872352881) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P07AtanUp = N3.frac (12436176441) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P07AtanH0 = N3.frac (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2c2fdafbf4308749
  have hBridge7 : q11EdgeS000G016082P07AtanP6 = N3.frac (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_23031b2bb549ad8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24872352881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24872352881 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24872352881 : Int) * (8945970085844876769459565579663583207602228526641923109325575116740578816511715503738604285015027842502705491951949198370213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (222507324838003638035957598758353958804388509796642621503614446221844446856472737479665240559312472886767381193045585957649007815133653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) = N3.frac (222507324838003638035957598758353958804388509796642621503614446221844446856472737479665240559312472886767381193045585957649007815133653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24872352881 : Int) * (56053462989435090717317503961518279247080190324221127856035140322222974383015820338741275468525608969750740358638329408304961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) = N3.frac (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat)) = N3.frac (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((222507324838003638035957598758353958804388509796642621503614446221844446856472737479665240559312472886767381193045585957649007815133653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) - ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat))) = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((222507324838003638035957598758353958804388509796642621503614446221844446856472737479665240559312472886767381193045585957649007815133653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1394181511675302751165368376248998085965277482648669693511124975630681865219792736470869958813197555081059268811061025695680922054942641 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3496933050650547090300021031042658237774289184709506072170842958031545542096908090894145641741477369563009575595585133454207917400639991810694564011002155283129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) + ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat))) = N3.frac (3496933050650547090300021031042658237774289184709506072170842958031545542096908090894145641741477369563009575595585133454207917400639991810694564011002155283129) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12436176441 : Int) * 1099511627776 - (24872352881 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P07AtanUp - q11EdgeS000G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3496933050650547090300021031042658237774289184709506072170842958031545542096908090894145641741477369563009575595585133454207917400639991810694564011002155283129 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) + ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P07AtanUp - q11EdgeS000G016082P07AtanDown)) = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P07AtanSeries.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529a531ca5807e65
  have hBridge52 : q11EdgeS000G016082P07AtanSeries.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497f32968afb8c63
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) - ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat))) = q11EdgeS000G016082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanH0) + ((q11EdgeS000G016082P07AtanDown * q11EdgeS000G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P07AtanUp - q11EdgeS000G016082P07AtanDown)) = q11EdgeS000G016082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d9f116c514c2f558 : q11EdgeS000G016082P07AtanShifted.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b41294ff1b21351b : q11EdgeS000G016082P07AtanShifted.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanShifted_exact : atanS q11EdgeS000G016082P07AtanReduced = q11EdgeS000G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P07AtanReduced q11EdgeS000G016082P07AtanRatio q11EdgeS000G016082P07AtanIndex q11EdgeS000G016082P07AtanSeries q11EdgeS000G016082P07AtanShifted
    q11EdgeS000G016082P07AtanIndex_exact q11EdgeS000G016082P07AtanRatio_exact q11EdgeS000G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07AtanSeries.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_529a531ca5807e65
  have hBridge5 : q11EdgeS000G016082P07AtanSeries.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_497f32968afb8c63
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P07AtanSeries.lo) = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P07AtanSeries.hi) = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P07AtanShifted.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9f116c514c2f558
  have hBridge17 : q11EdgeS000G016082P07AtanShifted.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b41294ff1b21351b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P07AtanSeries.lo) = q11EdgeS000G016082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P07AtanSeries.hi) = q11EdgeS000G016082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_153bd9315e95debc : q11EdgeS000G016082P07AtanPositive.lo = N3.frac (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5817fbdd46d1abed : q11EdgeS000G016082P07AtanPositive.hi = N3.frac (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P07AtanPositive_exact : atanP q11EdgeS000G016082P07AtanMagnitude = q11EdgeS000G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P07AtanMagnitude q11EdgeS000G016082P07AtanReduced q11EdgeS000G016082P07AtanShifted q11EdgeS000G016082P07AtanPositive
    q11EdgeS000G016082P07AtanReduced_exact q11EdgeS000G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07AtanMagnitude = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18113924331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18113924331249999999 rfl
  have hInt7 : (1 : Int) * 18113924331250000000 < (800747340711255481667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782633416380005481666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P07AtanShifted.lo = N3.frac (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d9f116c514c2f558
  have hBridge24 : q11EdgeS000G016082P07AtanShifted.hi = N3.frac (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b41294ff1b21351b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3496933050791166253749004901105242284990322360951951675507186583521996267343232960869281984099796557975504571436479537566571678728965445875168104822623996261049 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P07AtanShifted.hi) = N3.frac (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3496933050650547090290359353166748389708713181862100515435103585076790261120875994813025016415504205899266446781009674397496176667779338902623495221161402780999 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P07AtanShifted.lo) = N3.frac (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P07AtanPositive.lo = N3.frac (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_153bd9315e95debc
  have hBridge46 : q11EdgeS000G016082P07AtanPositive.hi = N3.frac (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5817fbdd46d1abed
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P07AtanShifted.hi) = q11EdgeS000G016082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P07AtanShifted.lo) = q11EdgeS000G016082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P07AtanValue_exact : atanI q11EdgeS000G016082P07AtanArgument = q11EdgeS000G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P07AtanArgument q11EdgeS000G016082P07AtanMagnitude q11EdgeS000G016082P07AtanPositive q11EdgeS000G016082P07AtanValue
    q11EdgeS000G016082P07AtanMagnitude_exact q11EdgeS000G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07AtanArgument = N3.frac (800747340711255481667) (18113924331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18113924331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18113924331249999999 rfl
  have hInt7 : (0 : Int) * 18113924331250000000 ≤ (800747340711255481667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800747340711255481667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P07AtanPositive.lo = N3.frac (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_153bd9315e95debc
  have hBridge10 : q11EdgeS000G016082P07AtanPositive.hi = N3.frac (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5817fbdd46d1abed
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702240714571 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1179147944555028822467461329896865754420962160584749398924808688464954829022341276998238975215132340197805863991589732616210843186085611276331010880845789120112748749737951232 rfl
  have hInt13 : (4565575890957465630239188206066525234961358014336831789934734455608533206621561894225844076500964627013195644827628489030388515845681666772095190872952603157824314726458499307 : Int) * 1099511627776 < ((1702240714571 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1769849654098605388227421267975118321811010658695447669920688505052852108158630029496099050961274714979427949738929135355992983236102539325412659624423049279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P07AtanPositive.lo) = N3.frac (1702240714571) 1099511627776 := root129_rdn_cert (1702240714571 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702240714573 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1179147960969934643291524711897110775952588968402282909145704937601314234093501999142165385934289657439232487934056131189168580526749499381431407153626212025878453218101428223 rfl
  have hInt17 : (4565575890960147727945634044507228668604889975450311491048470365665269084357420639464220483159607603664308961786808518217428010988194164580518233351038706292578371518926249749 : Int) * 1099511627776 ≤ (1702240714573 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1769849637683699567403357885974873300279383850877914159699792255916492703087469307352172640242117397738001325796462736783035245895438651220312263351642626374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082P07AtanPositive.hi) = N3.frac (1702240714573) 1099511627776 := root129_rup_cert (1702240714573 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P07AtanValue.lo = N3.frac (1702240714571) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082P07AtanValue.hi = N3.frac (1702240714573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702240714571 : Int) * 1099511627776 = (1702240714571 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P07AtanPositive.lo) = q11EdgeS000G016082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702240714573 : Int) * 1099511627776 = (1702240714573 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P07AtanPositive.hi) = q11EdgeS000G016082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P07 : EV := ⟨⟨((-1009993731673 : Rat) / 1099511627776), ((-504996865835 : Rat) / 549755813888)⟩, ⟨((545114668361 : Rat) / 2199023255552), ((136278667091 : Rat) / 549755813888)⟩, ⟨((1702240714571 : Rat) / 1099511627776), ((1702240714573 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082P07AtU_exact : edge q11EdgeS000G016082P07U q11EdgeS000G016082Y = q11EdgeS000G016082P07 := by
  refine q11Edge082_exact q11EdgeS000G016082P07U q11EdgeS000G016082Y q11EdgeS000G016082P07LogArgument q11EdgeS000G016082P07AtanArgument q11EdgeS000G016082P07LogValue q11EdgeS000G016082P07AtanValue q11EdgeS000G016082P07
    q11EdgeS000G016082P07LogArgument_exact q11EdgeS000G016082P07AtanArgument_exact q11EdgeS000G016082P07LogValue_exact q11EdgeS000G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P07U = N3.frac (800747340711255481667) (625100109228940180625) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (625100109228940180625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625100109228940180624 rfl
  have hInt18 : (0 : Int) * 625100109228940180625 ≤ (800747340711255481667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800747340711255481667 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P07LogValue.lo = N3.frac (545114668361) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082P07LogValue.hi = N3.frac (136278667091) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (545114668361 : Int) * (2199023255552 : Int) = (545114668361 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) = N3.frac (545114668361) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136278667091 : Int) * (549755813888 : Int) = (136278667091 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) = N3.frac (136278667091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P07AtanValue.lo = N3.frac (1702240714571) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082P07AtanValue.hi = N3.frac (1702240714573) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((545114668361 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653908587191 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1653908587191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374609677242534836492650414080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800747340711255481667 : Int) * (-1653908587191 : Int) * (1374609677242534836492650414080000 : Int) = (-1324362902972702870755722171527397 : Int) * 625100109228940180625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1324362902972702870755722171527397) (1374609677242534836492650414080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1702240714571 : Int) * (8591310482765842728079065088 : Int) = (385428243716400291320546875 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.lo) = N3.frac (385428243716400291320546875) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374609677242534836492650414080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374609677242534836492650414080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1324362902972702870755722171527397 : Int) * 8591310482765842728079065088 + (385428243716400291320546875 : Int) * 1374609677242534836492650414080000) * (1374609677242534836492650414080000 : Int) = (-1262694383978078824144434671527397 : Int) * 1374609677242534836492650414080000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.lo)) = N3.frac (-1262694383978078824144434671527397) (1374609677242534836492650414080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136278667091 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413477146797 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-413477146797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625100109228940180625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343652419310633709123162603520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800747340711255481667 : Int) * (-413477146797 : Int) * (343652419310633709123162603520000 : Int) = (-331090725742575157183397101270599 : Int) * 625100109228940180625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (-331090725742575157183397101270599) (343652419310633709123162603520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1702240714573 : Int) * (8591310482765842728079065088 : Int) = (385428243716853139428828125 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.hi) = N3.frac (385428243716853139428828125) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343652419310633709123162603520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343652419310633709123162603520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-331090725742575157183397101270599 : Int) * 8591310482765842728079065088 + (385428243716853139428828125 : Int) * 343652419310633709123162603520000) * (343652419310633709123162603520000 : Int) = (-315673595993901031606243976270599 : Int) * 343652419310633709123162603520000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.hi)) = N3.frac (-315673595993901031606243976270599) (343652419310633709123162603520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374609677242534836492650414080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1009993731673 : Int) * 1374609677242534836492650414080000 ≤ (-1262694383978078824144434671527397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654841954629474532527705505660928 rfl
  have hInt80 : (-1262694383978078824144434671527397 : Int) * 1099511627776 < ((-1009993731673 : Int)+1) * 1374609677242534836492650414080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719767722613060303964944908419071 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.lo))) = N3.frac (-1009993731673) 1099511627776 := root129_rdn_cert (-1009993731673 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343652419310633709123162603520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1009993731670 : Int)-1) * 343652419310633709123162603520000 < (-315673595993901031606243976270599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156645379480017035799615741362175 rfl
  have hInt84 : (-315673595993901031606243976270599 : Int) * 1099511627776 ≤ (-1009993731670 : Int) * 343652419310633709123162603520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187007039830616673323546862157824 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.hi))) = N3.frac (-1009993731670) 1099511627776 := root129_rup_cert (-1009993731670 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P07.g.lo = N3.frac (-1009993731673) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1009993731673 : Int) * 1099511627776 = (-1009993731673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.lo))) = q11EdgeS000G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P07.g.hi = N3.frac (-504996865835) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1009993731670 : Int) * 549755813888 = (-504996865835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P07AtanValue.hi))) = q11EdgeS000G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P07.l.lo = N3.frac (545114668361) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (545114668361 : Int) * 2199023255552 = (545114668361 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.lo) = q11EdgeS000G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P07.l.hi = N3.frac (136278667091) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136278667091 : Int) * 549755813888 = (136278667091 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P07LogValue.hi) = q11EdgeS000G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P07.a.lo = N3.frac (1702240714571) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702240714571 : Int) * 1099511627776 = (1702240714571 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082P07AtanValue.lo = q11EdgeS000G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P07.a.hi = N3.frac (1702240714573) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702240714573 : Int) * 1099511627776 = (1702240714573 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082P07AtanValue.hi = q11EdgeS000G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P07_exact : edge (q11EdgeS000G016082X - pinnedEdge 7) q11EdgeS000G016082Y = q11EdgeS000G016082P07 := by
  rw [q11EdgeS000G016082P07U_exact]
  exact q11EdgeS000G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
