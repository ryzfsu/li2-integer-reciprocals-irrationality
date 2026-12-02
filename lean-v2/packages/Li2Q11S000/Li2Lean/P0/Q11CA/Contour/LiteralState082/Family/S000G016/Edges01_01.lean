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
def q11EdgeS000G016082P01U : Rat := ((5078289690531842468543 : Rat) / 2500400436915760722500)
def q11EdgeS000G016082P01LogArgument : Rat := ((25794276009036848361850613854685911944542849 : Rat) / 6252002344928527116459967720873722006250000)
def q11EdgeS000G016082P01AtanArgument : Rat := ((5078289690531842468543 : Rat) / 72455697325000000000)
theorem q11EdgeS000G016082P01U_exact : q11EdgeS000G016082X - pinnedEdge 1 = q11EdgeS000G016082P01U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (12 : Int) * 5000800873831521445000) * (2500400436915760722500 : Int) = (5078289690531842468543 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 1) = N3.frac (5078289690531842468543) (2500400436915760722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P01U = N3.frac (5078289690531842468543) (2500400436915760722500) := rfl
  have hInt9 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078289690531842468543 : Int) * 2500400436915760722500 = (5078289690531842468543 : Int) * 2500400436915760722500 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 1) = q11EdgeS000G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P01LogArgument_exact : q11EdgeS000G016082P01U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P01LogArgument := by
  have hBridge1 : q11EdgeS000G016082P01U = N3.frac (5078289690531842468543) (2500400436915760722500) := rfl
  have hInt2 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078289690531842468543 : Int) * (5078289690531842468543 : Int) * (6252002344928527116459967720873722006250000 : Int) = (25789026180961996349694988854685911944542849 : Int) * 2500400436915760722500 * 2500400436915760722500 := rfl
  have hBridge6 : (q11EdgeS000G016082P01U * q11EdgeS000G016082P01U) = N3.frac (25789026180961996349694988854685911944542849) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01U ^ 2) = (q11EdgeS000G016082P01U * q11EdgeS000G016082P01U) := pow_two q11EdgeS000G016082P01U
  have hBridge8 : (q11EdgeS000G016082P01U ^ 2) = N3.frac (25789026180961996349694988854685911944542849) (6252002344928527116459967720873722006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25789026180961996349694988854685911944542849 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 6252002344928527116459967720873722006250000) * (6252002344928527116459967720873722006250000 : Int) = (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P01U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P01LogArgument = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := rfl
  have hInt23 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 = (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P01U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P01AtanArgument_exact : q11EdgeS000G016082P01U / q11EdgeS000G016082Y = q11EdgeS000G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P01U = N3.frac (5078289690531842468543) (2500400436915760722500) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078289690531842468543 : Int) * 1000160174766304289 * (72455697325000000000 : Int) = (5078289690531842468543 : Int) * 2500400436915760722500 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P01U / q11EdgeS000G016082Y) = N3.frac (5078289690531842468543) (72455697325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P01AtanArgument = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hInt10 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078289690531842468543 : Int) * 72455697325000000000 = (5078289690531842468543 : Int) * 72455697325000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P01U / q11EdgeS000G016082Y) = q11EdgeS000G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P01LogK : Int := 2
def q11EdgeS000G016082P01LogDown : Rat := ((1134080924689 : Rat) / 1099511627776)
def q11EdgeS000G016082P01LogUp : Rat := ((567040462345 : Rat) / 549755813888)
def q11EdgeS000G016082P01LogY : Rat := ((34569296913 : Rat) / 2233592552465)
theorem q11EdgeS000G016082P01LogK_exact : logRed q11EdgeS000G016082P01LogArgument = q11EdgeS000G016082P01LogK := by
  have hBridge1 : q11EdgeS000G016082P01LogArgument = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := rfl
  have hInt2 : (6252002344928527116459967720873722006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2773582302218543853298058554146713820209649 : Int) * 25794276009036848361850613854685911944542849 + (-11443141491339739648398639769345182429153383 : Int) * 6252002344928527116459967720873722006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P01LogArgument.num = (25794276009036848361850613854685911944542849 : Int) ∧ q11EdgeS000G016082P01LogArgument.den = (6252002344928527116459967720873722006250000 : Nat) := N3.canonical hInt2 (2773582302218543853298058554146713820209649) (-11443141491339739648398639769345182429153383) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25794276009036848361850613854685911944542849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25794276009036848361850613854685911944542849 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25794276009036848361850613854685911944542849 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6252002344928527116459967720873722006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6252002344928527116459967720873722006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6252002344928527116459967720873722006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25794276009036848361850613854685911944542849 : Int) * 1 * (25008009379714108465839870883494888025000000 : Int) = (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P01LogArgument / pow2z (2 : Int)) = N3.frac (25794276009036848361850613854685911944542849) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25794276009036848361850613854685911944542849 : Int) * 3 ≤ (4 : Int) * 25008009379714108465839870883494888025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22649209491745888777807641969921816266371453 rfl
  have hBridge42 : (q11EdgeS000G016082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt45 : (2 : Int) * 25008009379714108465839870883494888025000000 ≤ (25794276009036848361850613854685911944542849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27366809267682328153872099797067959783628547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25794276009036848361850613854685911944542849 : Int) - (Nat.log2 6252002344928527116459967720873722006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G016082P01LogDown_exact : rdn (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK) = q11EdgeS000G016082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogArgument = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := rfl
  have hInt10 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25794276009036848361850613854685911944542849 : Int) * 1 * (25008009379714108465839870883494888025000000 : Int) = (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK) = N3.frac (25794276009036848361850613854685911944542849) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25008009379714108465839870883494888025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134080924689 : Int) * 25008009379714108465839870883494888025000000 ≤ (25794276009036848361850613854685911944542849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22168580904323558552274967962796394945573824 rfl
  have hInt18 : (25794276009036848361850613854685911944542849 : Int) * 1099511627776 < ((1134080924689 : Int)+1) * 25008009379714108465839870883494888025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839428475390549913564902920698493079426175 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK)) = N3.frac (1134080924689) 1099511627776 := root129_rdn_cert (1134080924689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P01LogDown = N3.frac (1134080924689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134080924689 : Int) * 1099511627776 = (1134080924689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK)) = q11EdgeS000G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P01LogUp_exact : rup (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK) = q11EdgeS000G016082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogArgument = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := rfl
  have hInt10 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25794276009036848361850613854685911944542849 : Int) * 1 * (25008009379714108465839870883494888025000000 : Int) = (25794276009036848361850613854685911944542849 : Int) * 6252002344928527116459967720873722006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK) = N3.frac (25794276009036848361850613854685911944542849) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25008009379714108465839870883494888025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134080924690 : Int)-1) * 25008009379714108465839870883494888025000000 < (25794276009036848361850613854685911944542849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22168580904323558552274967962796394945573823 rfl
  have hInt18 : (25794276009036848361850613854685911944542849 : Int) * 1099511627776 ≤ (1134080924690 : Int) * 25008009379714108465839870883494888025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839428475390549913564902920698493079426176 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK)) = N3.frac (1134080924690) 1099511627776 := root129_rup_cert (1134080924690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P01LogUp = N3.frac (567040462345) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134080924690 : Int) * 549755813888 = (567040462345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P01LogArgument / pow2z q11EdgeS000G016082P01LogK)) = q11EdgeS000G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P01LogY_exact : logCoordinate q11EdgeS000G016082P01LogDown = q11EdgeS000G016082P01LogY := by
  have hBridge1 : q11EdgeS000G016082P01LogDown = N3.frac (1134080924689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134080924689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34569296913 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P01LogDown - (1 : Rat)) = N3.frac (34569296913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134080924689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233592552465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P01LogDown + (1 : Rat)) = N3.frac (2233592552465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34569296913 : Int) * 1099511627776 * (2233592552465 : Int) = (34569296913 : Int) * 1099511627776 * (2233592552465 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P01LogDown - (1 : Rat)) / (q11EdgeS000G016082P01LogDown + (1 : Rat))) = N3.frac (34569296913) (2233592552465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P01LogDown = ((q11EdgeS000G016082P01LogDown - (1 : Rat)) / (q11EdgeS000G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P01LogDown = N3.frac (34569296913) (2233592552465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt23 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34569296913 : Int) * 2233592552465 = (34569296913 : Int) * 2233592552465 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P01LogDown = q11EdgeS000G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P01LogH0 : Rat := ((237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868 : Rat) / 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125)
def q11EdgeS000G016082P01LogH1 : Rat := ((47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141 : Rat) / 143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375)
def q11EdgeS000G016082P01LogH2 : Rat := ((1912576223470191424311405787814826627526104265423955666933856533252790539488 : Rat) / 9561244901804540831128005976937933995763848529613315360423127173250812078125)
def q11EdgeS000G016082P01LogH3 : Rat := ((273835290425277089048317621405207701726813328289527 : Rat) / 1916489907887744607684722407870066841125947764298125)
def q11EdgeS000G016082P01LogH4 : Rat := ((54889047921299783915304596 : Rat) / 493904633352284263980046275)
def q11EdgeS000G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P01LogP1 : Rat := ((1195036289059151329569 : Rat) / 4988935690427113777576225)
def q11EdgeS000G016082P01LogP2 : Rat := ((1428111732168267491758606338671780453725761 : Rat) / 24889479323217462437463927374935933001635685250625)
def q11EdgeS000G016082P01LogP3 : Rat := ((1706645344772203014641383652146964017374076564479273842856327009 : Rat) / 124172011711747283521142934765427714230699331553419680005495158094166390625)
def q11EdgeS000G016082P01LogP4 : Rat := ((2039503119556649382217671997236202578693561905431658875404346994954425316226195029121 : Rat) / 619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625)
def q11EdgeS000G016082P01LogP5 : Rat := ((2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849 : Rat) / 3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625)
def q11EdgeS000G016082P01LogP6 : Rat := ((2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081 : Rat) / 15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625)
theorem q11EdgeS000G016082P01LogH6_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 6 0 = q11EdgeS000G016082P01LogH6 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P01LogH5_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 5 1 = q11EdgeS000G016082P01LogH5 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4988935690427113777576225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH6)) = q11EdgeS000G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 5 0 q11EdgeS000G016082P01LogH6 q11EdgeS000G016082P01LogH5 q11EdgeS000G016082P01LogH6_exact hBridge32
theorem q11EdgeS000G016082P01LogH4_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 4 2 = q11EdgeS000G016082P01LogH4 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH4 = N3.frac (54889047921299783915304596) (493904633352284263980046275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54878292594698251553338475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (1 : Int) * (54878292594698251553338475 : Int) = (1195036289059151329569 : Int) * 4988935690427113777576225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH5) = N3.frac (1195036289059151329569) (54878292594698251553338475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54878292594698251553338475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493904633352284263980046275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54878292594698251553338475 + (1195036289059151329569 : Int) * 9) * (493904633352284263980046275 : Int) = (54889047921299783915304596 : Int) * 9 * 54878292594698251553338475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH5)) = N3.frac (54889047921299783915304596) (493904633352284263980046275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493904633352284263980046275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493904633352284263980046275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54889047921299783915304596 : Int) * 493904633352284263980046275 = (54889047921299783915304596 : Int) * 493904633352284263980046275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH5)) = q11EdgeS000G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 4 1 q11EdgeS000G016082P01LogH5 q11EdgeS000G016082P01LogH4 q11EdgeS000G016082P01LogH5_exact hBridge32
theorem q11EdgeS000G016082P01LogH3_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 3 3 = q11EdgeS000G016082P01LogH3 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH3 = N3.frac (273835290425277089048317621405207701726813328289527) (1916489907887744607684722407870066841125947764298125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH4 = N3.frac (54889047921299783915304596) (493904633352284263980046275) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493904633352284263980046275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273784272555392086812103201124295263017992537756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (54889047921299783915304596 : Int) * (273784272555392086812103201124295263017992537756875 : Int) = (7288267126428890887774325844634101260112933236 : Int) * 4988935690427113777576225 * 493904633352284263980046275 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH4) = N3.frac (7288267126428890887774325844634101260112933236) (273784272555392086812103201124295263017992537756875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273784272555392086812103201124295263017992537756875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1916489907887744607684722407870066841125947764298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273784272555392086812103201124295263017992537756875 + (7288267126428890887774325844634101260112933236 : Int) * 7) * (1916489907887744607684722407870066841125947764298125 : Int) = (273835290425277089048317621405207701726813328289527 : Int) * 7 * 273784272555392086812103201124295263017992537756875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH4)) = N3.frac (273835290425277089048317621405207701726813328289527) (1916489907887744607684722407870066841125947764298125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1916489907887744607684722407870066841125947764298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1916489907887744607684722407870066841125947764298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273835290425277089048317621405207701726813328289527 : Int) * 1916489907887744607684722407870066841125947764298125 = (273835290425277089048317621405207701726813328289527 : Int) * 1916489907887744607684722407870066841125947764298125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH4)) = q11EdgeS000G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 3 2 q11EdgeS000G016082P01LogH4 q11EdgeS000G016082P01LogH3 q11EdgeS000G016082P01LogH4_exact hBridge32
theorem q11EdgeS000G016082P01LogH2_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 2 4 = q11EdgeS000G016082P01LogH2 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH2 = N3.frac (1912576223470191424311405787814826627526104265423955666933856533252790539488) (9561244901804540831128005976937933995763848529613315360423127173250812078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH3 = N3.frac (273835290425277089048317621405207701726813328289527) (1916489907887744607684722407870066841125947764298125) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1916489907887744607684722407870066841125947764298125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (273835290425277089048317621405207701726813328289527 : Int) * (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) = (327243109283258085804592427239828373334559501292594849231098602628123863 : Int) * 4988935690427113777576225 * 1916489907887744607684722407870066841125947764298125 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH3) = N3.frac (327243109283258085804592427239828373334559501292594849231098602628123863) (9561244901804540831128005976937933995763848529613315360423127173250812078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9561244901804540831128005976937933995763848529613315360423127173250812078125 + (327243109283258085804592427239828373334559501292594849231098602628123863 : Int) * 5) * (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) = (1912576223470191424311405787814826627526104265423955666933856533252790539488 : Int) * 5 * 9561244901804540831128005976937933995763848529613315360423127173250812078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH3)) = N3.frac (1912576223470191424311405787814826627526104265423955666933856533252790539488) (9561244901804540831128005976937933995763848529613315360423127173250812078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1912576223470191424311405787814826627526104265423955666933856533252790539488 : Int) * 9561244901804540831128005976937933995763848529613315360423127173250812078125 = (1912576223470191424311405787814826627526104265423955666933856533252790539488 : Int) * 9561244901804540831128005976937933995763848529613315360423127173250812078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH3)) = q11EdgeS000G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 2 3 q11EdgeS000G016082P01LogH3 q11EdgeS000G016082P01LogH2 q11EdgeS000G016082P01LogH3_exact hBridge32
theorem q11EdgeS000G016082P01LogH1_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 1 5 = q11EdgeS000G016082P01LogH1 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH1 = N3.frac (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141) (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH2 = N3.frac (1912576223470191424311405787814826627526104265423955666933856533252790539488) (9561244901804540831128005976937933995763848529613315360423127173250812078125) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9561244901804540831128005976937933995763848529613315360423127173250812078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (1912576223470191424311405787814826627526104265423955666933856533252790539488 : Int) * (47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125 : Int) = (2285597992638583688349045438830313314777909786168708392467904973119269648726647100822179996520672 : Int) * 4988935690427113777576225 * 9561244901804540831128005976937933995763848529613315360423127173250812078125 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH2) = N3.frac (2285597992638583688349045438830313314777909786168708392467904973119269648726647100822179996520672) (47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125 + (2285597992638583688349045438830313314777909786168708392467904973119269648726647100822179996520672 : Int) * 3) * (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 : Int) = (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141 : Int) * 3 * 47700435935526958584817931870555099170035843868710351263088215748098660506719184951661637017842578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH2)) = N3.frac (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141) (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141 : Int) * 143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 = (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141 : Int) * 143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH2)) = q11EdgeS000G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 1 4 q11EdgeS000G016082P01LogH2 q11EdgeS000G016082P01LogH1 q11EdgeS000G016082P01LogH2_exact hBridge32
theorem q11EdgeS000G016082P01LogH0_exact : hsum (q11EdgeS000G016082P01LogY ^ 2) 0 6 = q11EdgeS000G016082P01LogH0 := by
  have hBridge1 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt2 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge6 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge8 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P01LogH0 = N3.frac (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868) (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P01LogH1 = N3.frac (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141) (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375) := rfl
  have hInt19 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1195036289059151329569 : Int) * (47707292729504874335882979006871590109980177598068857388265619463018018315665364892964103557832140141 : Int) * (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) = (19003982021508711876284211720890158212804261014205219780301233276899928532751895945431301600088593245954850373886961709743 : Int) * 4988935690427113777576225 * 143101307806580875754453795611665297510107531606131053789264647244295981520157554854984911053527734375 := rfl
  have hBridge23 : ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH1) = N3.frac (19003982021508711876284211720890158212804261014205219780301233276899928532751895945431301600088593245954850373886961709743) (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 + (19003982021508711876284211720890158212804261014205219780301233276899928532751895945431301600088593245954850373886961709743 : Int) * 1) * (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) = (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868 : Int) * 1 * 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH1)) = N3.frac (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868) (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868 : Int) * 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 = (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868 : Int) * 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P01LogY ^ 2) * q11EdgeS000G016082P01LogH1)) = q11EdgeS000G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 0 5 q11EdgeS000G016082P01LogH1 q11EdgeS000G016082P01LogH0 q11EdgeS000G016082P01LogH1_exact hBridge32
theorem q11EdgeS000G016082P01LogP0_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P01LogP0 := by
  have hBridge1 : q11EdgeS000G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P01LogP1_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P01LogP1 := by
  have hBridge1 : q11EdgeS000G016082P01LogP1 = N3.frac (1195036289059151329569) (4988935690427113777576225) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1195036289059151329569 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 1 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP0 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1195036289059151329569 : Int) * 4988935690427113777576225 = (1195036289059151329569 : Int) * 4988935690427113777576225 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP0 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 0 q11EdgeS000G016082P01LogP0 q11EdgeS000G016082P01LogP1 q11EdgeS000G016082P01LogP0_exact hBridge19
theorem q11EdgeS000G016082P01LogP2_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P01LogP2 := by
  have hBridge1 : q11EdgeS000G016082P01LogP2 = N3.frac (1428111732168267491758606338671780453725761) (24889479323217462437463927374935933001635685250625) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP1 = N3.frac (1195036289059151329569) (4988935690427113777576225) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24889479323217462437463927374935933001635685250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195036289059151329569 : Int) * (1195036289059151329569 : Int) * (24889479323217462437463927374935933001635685250625 : Int) = (1428111732168267491758606338671780453725761 : Int) * 4988935690427113777576225 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP1 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (1428111732168267491758606338671780453725761) (24889479323217462437463927374935933001635685250625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24889479323217462437463927374935933001635685250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24889479323217462437463927374935933001635685250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1428111732168267491758606338671780453725761 : Int) * 24889479323217462437463927374935933001635685250625 = (1428111732168267491758606338671780453725761 : Int) * 24889479323217462437463927374935933001635685250625 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP1 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 1 q11EdgeS000G016082P01LogP1 q11EdgeS000G016082P01LogP2 q11EdgeS000G016082P01LogP1_exact hBridge19
theorem q11EdgeS000G016082P01LogP3_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P01LogP3 := by
  have hBridge1 : q11EdgeS000G016082P01LogP3 = N3.frac (1706645344772203014641383652146964017374076564479273842856327009) (124172011711747283521142934765427714230699331553419680005495158094166390625) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP2 = N3.frac (1428111732168267491758606338671780453725761) (24889479323217462437463927374935933001635685250625) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (24889479323217462437463927374935933001635685250625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124172011711747283521142934765427714230699331553419680005495158094166390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1428111732168267491758606338671780453725761 : Int) * (1195036289059151329569 : Int) * (124172011711747283521142934765427714230699331553419680005495158094166390625 : Int) = (1706645344772203014641383652146964017374076564479273842856327009 : Int) * 24889479323217462437463927374935933001635685250625 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP2 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (1706645344772203014641383652146964017374076564479273842856327009) (124172011711747283521142934765427714230699331553419680005495158094166390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124172011711747283521142934765427714230699331553419680005495158094166390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124172011711747283521142934765427714230699331553419680005495158094166390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1706645344772203014641383652146964017374076564479273842856327009 : Int) * 124172011711747283521142934765427714230699331553419680005495158094166390625 = (1706645344772203014641383652146964017374076564479273842856327009 : Int) * 124172011711747283521142934765427714230699331553419680005495158094166390625 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP2 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 2 q11EdgeS000G016082P01LogP2 q11EdgeS000G016082P01LogP3 q11EdgeS000G016082P01LogP2_exact hBridge19
theorem q11EdgeS000G016082P01LogP4_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P01LogP4 := by
  have hBridge1 : q11EdgeS000G016082P01LogP4 = N3.frac (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121) (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP3 = N3.frac (1706645344772203014641383652146964017374076564479273842856327009) (124172011711747283521142934765427714230699331553419680005495158094166390625) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (124172011711747283521142934765427714230699331553419680005495158094166390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1706645344772203014641383652146964017374076564479273842856327009 : Int) * (1195036289059151329569 : Int) * (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 : Int) = (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121 : Int) * 124172011711747283521142934765427714230699331553419680005495158094166390625 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP3 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121) (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121 : Int) * 619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 = (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121 : Int) * 619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP3 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 3 q11EdgeS000G016082P01LogP3 q11EdgeS000G016082P01LogP4 q11EdgeS000G016082P01LogP3_exact hBridge19
theorem q11EdgeS000G016082P01LogP5_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P01LogP5 := by
  have hBridge1 : q11EdgeS000G016082P01LogP5 = N3.frac (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849) (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP4 = N3.frac (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121) (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2039503119556649382217671997236202578693561905431658875404346994954425316226195029121 : Int) * (1195036289059151329569 : Int) * (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 : Int) = (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849 : Int) * 619486180980869592010622491825390898312153816476757808611535269455826759827521882489112169062890625 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP4 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849) (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849 : Int) * 3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 = (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849 : Int) * 3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP4 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 4 q11EdgeS000G016082P01LogP4 q11EdgeS000G016082P01LogP5 q11EdgeS000G016082P01LogP4_exact hBridge19
theorem q11EdgeS000G016082P01LogP6_exact : (q11EdgeS000G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P01LogP6 := by
  have hBridge1 : q11EdgeS000G016082P01LogP6 = N3.frac (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081) (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625) := rfl
  have hBridge2 : q11EdgeS000G016082P01LogP5 = N3.frac (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849) (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625) := rfl
  have hBridge3 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hInt4 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge8 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge10 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge9.trans hBridge8
  have hInt11 : (3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2437280239519540924181448310569307550498645763529169103303815872664064591264387584206099477487405823378849 : Int) * (1195036289059151329569 : Int) * (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 : Int) = (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081 : Int) * 3090576718021850597732541609408233478051680212222219898808551344731576723533754976495706251112857550271308674999904775390625 * 4988935690427113777576225 := rfl
  have hBridge15 : (q11EdgeS000G016082P01LogP5 * (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081) (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081 : Int) * 15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 = (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081 : Int) * 15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 := rfl
  have hBridge19 : (q11EdgeS000G016082P01LogP5 * (q11EdgeS000G016082P01LogY ^ 2)) = q11EdgeS000G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01LogY ^ 2) 5 q11EdgeS000G016082P01LogP5 q11EdgeS000G016082P01LogP6 q11EdgeS000G016082P01LogP5_exact hBridge19
def q11EdgeS000G016082P01LogPositive : QI := ⟨((1558283755591 : Rat) / 1099511627776), ((1558283755593 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P01LogPositive_exact : logPos q11EdgeS000G016082P01LogArgument q11EdgeS000G016082P01LogK = q11EdgeS000G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P01LogArgument q11EdgeS000G016082P01LogK q11EdgeS000G016082P01LogDown q11EdgeS000G016082P01LogUp q11EdgeS000G016082P01LogY q11EdgeS000G016082P01LogH0 q11EdgeS000G016082P01LogP6 q11EdgeS000G016082P01LogPositive
    q11EdgeS000G016082P01LogDown_exact q11EdgeS000G016082P01LogUp_exact q11EdgeS000G016082P01LogY_exact q11EdgeS000G016082P01LogH0_exact q11EdgeS000G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01LogDown = N3.frac (1134080924689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P01LogUp = N3.frac (567040462345) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G016082P01LogY = N3.frac (34569296913) (2233592552465) := rfl
  have hBridge7 : q11EdgeS000G016082P01LogH0 = N3.frac (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868) (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125) := rfl
  have hBridge8 : q11EdgeS000G016082P01LogP6 = N3.frac (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081) (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134080924689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134080924688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233592552465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233592552464 rfl
  have hInt15 : (0 : Int) * 2233592552465 ≤ (34569296913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34569296913 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G016082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34569296913 : Int) * (237993411269704004737281988136154867968192180602125137428038754777608307640631885086114812637290119964136722825366554666787868 : Int) * (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) = (8227264897520118061388259608485681100942748531079782994530800885177938870844450138476799531665846732761631283076880676336035588878251484 : Int) * 2233592552465 * 237974407287682496025405703924433977809979376341110932208258453544331407712099133190169381335690031370890767974992667705078125 := rfl
  have hBridge21 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0) = N3.frac (8227264897520118061388259608485681100942748531079782994530800885177938870844450138476799531665846732761631283076880676336035588878251484) (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8227264897520118061388259608485681100942748531079782994530800885177938870844450138476799531665846732761631283076880676336035588878251484 : Int) * (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) = (16454529795040236122776519216971362201885497062159565989061601770355877741688900276953599063331693465523262566153761352672071177756502968 : Int) * 1 * 531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) = N3.frac (16454529795040236122776519216971362201885497062159565989061601770355877741688900276953599063331693465523262566153761352672071177756502968) (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34439067785720289122977719896820977224228170228304318886373033121092835757626721802026343638925432419519293177941922670768566388551420174536775605378531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34569296913 : Int) * (2912638332832631695717259975129904463021805109709135294312349282182016512220140979148315199147715228820505387956893102342886081 : Int) * (34439067785720289122977719896820977224228170228304318886373033121092835757626721802026343638925432419519293177941922670768566388551420174536775605378531494140625 : Int) = (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 2233592552465 * 15418688492542304543799154056256170121787302199811966136722893615521283411948503406126279720454902532961062407820488045364882398415496623340087890625 := rfl
  have hBridge31 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) = N3.frac (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953) (34439067785720289122977719896820977224228170228304318886373033121092835757626721802026343638925432419519293177941922670768566388551420174536775605378531494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233592552465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34569296913 : Int) * (34569296913 : Int) * (4988935690427113777576225 : Int) = (1195036289059151329569 : Int) * 2233592552465 * 2233592552465 := rfl
  have hBridge36 : (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) = N3.frac (1195036289059151329569) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G016082P01LogY ^ 2) = (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogY) := pow_two q11EdgeS000G016082P01LogY
  have hBridge38 : (q11EdgeS000G016082P01LogY ^ 2) = N3.frac (1195036289059151329569) (4988935690427113777576225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4988935690427113777576225 - (1195036289059151329569 : Int) * 1) * (4988935690427113777576225 : Int) = (4987740654138054626246656 : Int) * 1 * 4988935690427113777576225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2)) = N3.frac (4987740654138054626246656) (4988935690427113777576225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34439067785720289122977719896820977224228170228304318886373033121092835757626721802026343638925432419519293177941922670768566388551420174536775605378531494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4988935690427113777576225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34430818343691145570757224336672394554140753386862997869280319786884732698678017311196161357916507512399047320531509068348930117325818948039423190630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4987740654138054626246656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 4988935690427113777576225 * (34430818343691145570757224336672394554140753386862997869280319786884732698678017311196161357916507512399047320531509068348930117325818948039423190630400000000000 : Int) = (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 34439067785720289122977719896820977224228170228304318886373033121092835757626721802026343638925432419519293177941922670768566388551420174536775605378531494140625 * (4987740654138054626246656 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))) = N3.frac (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953) (34430818343691145570757224336672394554140753386862997869280319786884732698678017311196161357916507512399047320531509068348930117325818948039423190630400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34430818343691145570757224336672394554140753386862997869280319786884732698678017311196161357916507512399047320531509068348930117325818948039423190630400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * (17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 : Int) = (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 1 * 34430818343691145570757224336672394554140753386862997869280319786884732698678017311196161357916507512399047320531509068348930117325818948039423190630400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2)))) = N3.frac (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953) (17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G016082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G016082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G016082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((567040462345 : Int) * 1099511627776 - (1134080924689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134080924689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134080924689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134080924689 : Int) = (1 : Int) * 1099511627776 * (1134080924689 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) / q11EdgeS000G016082P01LogDown) = N3.frac (1) (1134080924689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16454529795040236122776519216971362201885497062159565989061601770355877741688900276953599063331693465523262566153761352672071177756502968 : Int) * 17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 - (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125) * (1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000 : Int) = (41035463601724048618117509639385431970412123571147390809762719234361948261966984797684035151770335035238328092859345299413010869129191853738556743153127336505123 : Int) * 531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 * 17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) = N3.frac (41035463601724048618117509639385431970412123571147390809762719234361948261966984797684035151770335035238328092859345299413010869129191853738556743153127336505123) (1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G016082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((41035463601724048618117509639385431970412123571147390809762719234361948261966984797684035151770335035238328092859345299413010869129191853738556743153127336505123 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000) * (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Int) = (18346567991874156678101205389028536070289003016426579176438013701217787634135536144582343269767028078331685745168891134135846949446919440061974731860566422839975245635339 : Int) * 1325586506232109104474153136961887190334419005394225417967292311795062208899103666481052212279785539227363321840463099131433809517044029499517792839270400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogK : Rat) * L2.lo)) = N3.frac (18346567991874156678101205389028536070289003016426579176438013701217787634135536144582343269767028078331685745168891134135846949446919440061974731860566422839975245635339) (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16454529795040236122776519216971362201885497062159565989061601770355877741688900276953599063331693465523262566153761352672071177756502968 : Int) * 17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 + (100687859327876561424424630579076663127524610030755637057571242498312549320006746326896649983048092290667785538998092099892924867423967953 : Int) * 531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125) * (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) = (8207092720344809723626603113944384992174296992851313723176871604861336926014770153805755056873123214834534035391346941125154741620439511984388050716542125513977 : Int) * 531537863795040243851888143715746555976965005950750799584759578204496814983534088765344426703273828171763833541967951949045023060986328125 * 17215409171845572785378612168336197277070376693431498934640159893442366349339008655598080678958253756199523660265754534174465058662909474019711595315200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) = N3.frac (8207092720344809723626603113944384992174296992851313723176871604861336926014770153805755056873123214834534035391346941125154741620439511984388050716542125513977) (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134080924689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((8207092720344809723626603113944384992174296992851313723176871604861336926014770153805755056873123214834534035391346941125154741620439511984388050716542125513977 : Int) * 1134080924689 + (1 : Int) * 265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000) * (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) = (8207092720578582548364948104085591995833487201173433201438111420117645945500063539583976285903350704715256486655904932620664777803607290030186665019262125513977 : Int) * 265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 * 1134080924689 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) / q11EdgeS000G016082P01LogDown)) = N3.frac (8207092720578582548364948104085591995833487201173433201438111420117645945500063539583976285903350704715256486655904932620664777803607290030186665019262125513977) (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G016082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8207092720578582548364948104085591995833487201173433201438111420117645945500063539583976285903350704715256486655904932620664777803607290030186665019262125513977 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000) * (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Int) = (18346567991885571366835174177051062888821264917878176340286614051579259629267058776650956264840706064867819131545646509547419602411467982978725163510735088367942018932981 : Int) * 265117301246421820894830627392377438066883801078845083593458462359012441779820733296210442455957107845472664368092619826286761903408805899903558567854080000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) / q11EdgeS000G016082P01LogDown)) + ((q11EdgeS000G016082P01LogK : Rat) * L2.hi)) = N3.frac (18346567991885571366835174177051062888821264917878176340286614051579259629267058776650956264840706064867819131545646509547419602411467982978725163510735088367942018932981) (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558283755591 : Int) * 12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 ≤ (18346567991874156678101205389028536070289003016426579176438013701217787634135536144582343269767028078331685745168891134135846949446919440061974731860566422839975245635339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11469975156169422050818959696136950344138779513190785880491390281626165911489510796826356879384950079425907005038209447502311867175046433510036755814687092057023199576064 rfl
  have hInt114 : (18346567991874156678101205389028536070289003016426579176438013701217787634135536144582343269767028078331685745168891134135846949446919440061974731860566422839975245635339 : Int) * 1099511627776 < ((1558283755591 : Int)+1) * 12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1475205568753518422561442032006479248970781086362196716845448700747488472290798446152668631159830577091312934810063004953096428889836667071191689881312907942976800423935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogK : Rat) * L2.lo))) = N3.frac (1558283755591) 1099511627776 := root129_rdn_cert (1558283755591 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558283755593 : Int)-1) * 12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 < (18346567991885571366835174177051062888821264917878176340286614051579259629267058776650956264840706064867819131545646509547419602411467982978725163510735088367942018932981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11075377421688872320864912369015367187223713811837355328380534661751307922853813885893683396442400919074132693326150604184424014475425292956387529723132452189749962080255 rfl
  have hInt118 : (18346567991885571366835174177051062888821264917878176340286614051579259629267058776650956264840706064867819131545646509547419602411467982978725163510735088367942018932981 : Int) * 1099511627776 ≤ (1558283755593 : Int) * 12945180724922940473380401728143429593109560599552982597336838982373654383780309242979025510544780656517219939848272452455408296064883100581228445696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1869803303234068152515489359128062405885846787715627268956304320622346460926495357085342114102379737443087246522121848270984281589457807624840915972867547810250037919744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) / q11EdgeS000G016082P01LogDown)) + ((q11EdgeS000G016082P01LogK : Rat) * L2.hi))) = N3.frac (1558283755593) 1099511627776 := root129_rup_cert (1558283755593 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G016082P01LogPositive.lo = N3.frac (1558283755591) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G016082P01LogPositive.hi = N3.frac (1558283755593) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558283755591 : Int) * 1099511627776 = (1558283755591 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogK : Rat) * L2.lo))) = q11EdgeS000G016082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558283755593 : Int) * 1099511627776 = (1558283755593 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G016082P01LogY * q11EdgeS000G016082P01LogP6) / ((1 : Rat) - (q11EdgeS000G016082P01LogY ^ 2))))) + ((q11EdgeS000G016082P01LogUp - q11EdgeS000G016082P01LogDown) / q11EdgeS000G016082P01LogDown)) + ((q11EdgeS000G016082P01LogK : Rat) * L2.hi))) = q11EdgeS000G016082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G016082P01LogValue : QI := ⟨((1558283755591 : Rat) / 1099511627776), ((1558283755593 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P01LogValue_exact : logI q11EdgeS000G016082P01LogArgument = q11EdgeS000G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P01LogArgument q11EdgeS000G016082P01LogK q11EdgeS000G016082P01LogPositive q11EdgeS000G016082P01LogValue q11EdgeS000G016082P01LogK_exact q11EdgeS000G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01LogArgument = N3.frac (25794276009036848361850613854685911944542849) (6252002344928527116459967720873722006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6252002344928527116459967720873722006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6252002344928527116459967720873722006249999 rfl
  have hInt7 : (0 : Int) * 6252002344928527116459967720873722006250000 < (25794276009036848361850613854685911944542849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25794276009036848361850613854685911944542848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P01LogPositive.lo = N3.frac (1558283755591) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082P01LogPositive.hi = N3.frac (1558283755593) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082P01LogValue.lo = N3.frac (1558283755591) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082P01LogValue.hi = N3.frac (1558283755593) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558283755591 : Int) * 1099511627776 = (1558283755591 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082P01LogPositive.lo = q11EdgeS000G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558283755593 : Int) * 1099511627776 = (1558283755593 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082P01LogPositive.hi = q11EdgeS000G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P01AtanMagnitude : Rat := ((5078289690531842468543 : Rat) / 72455697325000000000)
def q11EdgeS000G016082P01AtanReduced : Rat := ((72455697325000000000 : Rat) / 5078289690531842468543)
def q11EdgeS000G016082P01AtanRatio : Rat := ((72455697325000000000 : Rat) / 5078289690531842468543)
def q11EdgeS000G016082P01AtanDown : Rat := ((15687541783 : Rat) / 1099511627776)
def q11EdgeS000G016082P01AtanUp : Rat := ((1960942723 : Rat) / 137438953472)
def q11EdgeS000G016082P01AtanIndex : Nat := 0
theorem q11EdgeS000G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P01AtanArgument = q11EdgeS000G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P01AtanArgument = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt5 : (0 : Int) * 72455697325000000000 ≤ (5078289690531842468543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078289690531842468543 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P01AtanMagnitude = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hInt8 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078289690531842468543 : Int) * 72455697325000000000 = (5078289690531842468543 : Int) * 72455697325000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P01AtanArgument = q11EdgeS000G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P01AtanMagnitude = q11EdgeS000G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P01AtanMagnitude = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt5 : (1 : Int) * 72455697325000000000 < (5078289690531842468543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5005833993206842468542 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72455697325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72455697325000000000 * (5078289690531842468543 : Int) = (72455697325000000000 : Int) * 1 * (5078289690531842468543 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P01AtanMagnitude) = N3.frac (72455697325000000000) (5078289690531842468543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P01AtanReduced = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hInt14 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72455697325000000000 : Int) * 5078289690531842468543 = (72455697325000000000 : Int) * 5078289690531842468543 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P01AtanMagnitude) = q11EdgeS000G016082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P01AtanIndex_exact : atIdx q11EdgeS000G016082P01AtanReduced = q11EdgeS000G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P01AtanReduced = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078289690531842468543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078289690531842468542 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (72455697325000000000 : Int) * 8 < (1 : Int) * 5078289690531842468543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4498644111931842468542 rfl
  have hBridge13 : q11EdgeS000G016082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P01AtanIndex]
theorem q11EdgeS000G016082P01AtanRatio_exact : (q11EdgeS000G016082P01AtanReduced - (q11EdgeS000G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P01AtanReduced * ((q11EdgeS000G016082P01AtanIndex : Rat) / 4)) = q11EdgeS000G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P01AtanReduced = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72455697325000000000 : Int) * 1 - (0 : Int) * 5078289690531842468543) * (5078289690531842468543 : Int) = (72455697325000000000 : Int) * 5078289690531842468543 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P01AtanReduced - ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (72455697325000000000) (5078289690531842468543) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72455697325000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078289690531842468543 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P01AtanReduced * ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P01AtanReduced * ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (72455697325000000000 : Int) * 1 * (5078289690531842468543 : Int) = (72455697325000000000 : Int) * 5078289690531842468543 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P01AtanReduced - ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P01AtanReduced * ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (72455697325000000000) (5078289690531842468543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P01AtanRatio = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hInt35 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078289690531842468543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (72455697325000000000 : Int) * 5078289690531842468543 = (72455697325000000000 : Int) * 5078289690531842468543 := rfl
  have hBridge38 : ((q11EdgeS000G016082P01AtanReduced - ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P01AtanReduced * ((q11EdgeS000G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P01AtanDown_exact : rdn q11EdgeS000G016082P01AtanRatio = q11EdgeS000G016082P01AtanDown := by
  have hBridge1 : q11EdgeS000G016082P01AtanRatio = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hInt2 : 0 < (5078289690531842468543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15687541783 : Int) * 5078289690531842468543 ≤ (72455697325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059500681957824367831 rfl
  have hInt4 : (72455697325000000000 : Int) * 1099511627776 < ((15687541783 : Int)+1) * 5078289690531842468543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4018789008574018100711 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P01AtanRatio) = N3.frac (15687541783) 1099511627776 := root129_rdn_cert (15687541783 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15687541783 : Int) * 1099511627776 = (15687541783 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P01AtanRatio) = q11EdgeS000G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P01AtanUp_exact : rup q11EdgeS000G016082P01AtanRatio = q11EdgeS000G016082P01AtanUp := by
  have hBridge1 : q11EdgeS000G016082P01AtanRatio = N3.frac (72455697325000000000) (5078289690531842468543) := rfl
  have hInt2 : 0 < (5078289690531842468543 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15687541784 : Int)-1) * 5078289690531842468543 < (72455697325000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059500681957824367830 rfl
  have hInt4 : (72455697325000000000 : Int) * 1099511627776 ≤ (15687541784 : Int) * 5078289690531842468543 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4018789008574018100712 rfl
  have hBridge5 : (rup q11EdgeS000G016082P01AtanRatio) = N3.frac (15687541784) 1099511627776 := root129_rup_cert (15687541784 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P01AtanUp = N3.frac (1960942723) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15687541784 : Int) * 137438953472 = (1960942723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P01AtanRatio) = q11EdgeS000G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P01AtanH0 : Rat := ((8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G016082P01AtanH1 : Rat := ((2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G016082P01AtanH2 : Rat := ((1224247005424212669300313578753201187522106749755106626735503237954646853813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G016082P01AtanH3 : Rat := ((144665757225872809996071241844726745075715551007519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G016082P01AtanH4 : Rat := ((13295969125056180584396135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P01AtanP1 : Rat := ((246098967193370819089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G016082P01AtanP2 : Rat := ((60564701653643806688885835801150766789921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G016082P01AtanP3 : Rat := ((14904910525336378578728510252476652179936348414554442959601969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G016082P01AtanP4 : Rat := ((3668083086394884852478567359601138992778777893456785282424546466148385082947186241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G016082P01AtanP5 : Rat := ((902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G016082P01AtanP6 : Rat := ((222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G016082P01AtanH6_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 6 0 = q11EdgeS000G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P01AtanH5_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 5 1 = q11EdgeS000G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-246098967193370819089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH6)) = q11EdgeS000G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 5 0 q11EdgeS000G016082P01AtanH6 q11EdgeS000G016082P01AtanH5 q11EdgeS000G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d1f75639041f3ff5 : q11EdgeS000G016082P01AtanH4 = N3.frac (13295969125056180584396135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanH4_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 4 2 = q11EdgeS000G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH4 = N3.frac (13295969125056180584396135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1f75639041f3ff5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-246098967193370819089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-246098967193370819089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH5) = N3.frac (-246098967193370819089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-246098967193370819089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295969125056180584396135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH5)) = N3.frac (13295969125056180584396135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295969125056180584396135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295969125056180584396135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH5)) = q11EdgeS000G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 4 1 q11EdgeS000G016082P01AtanH5 q11EdgeS000G016082P01AtanH4 q11EdgeS000G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c958485479e7a80c : q11EdgeS000G016082P01AtanH3 = N3.frac (144665757225872809996071241844726745075715551007519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanH3_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 3 3 = q11EdgeS000G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH3 = N3.frac (144665757225872809996071241844726745075715551007519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c958485479e7a80c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH4 = N3.frac (13295969125056180584396135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d1f75639041f3ff5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-246098967193370819089 : Int) * (13295969125056180584396135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3272124269511272299079513455039124317395821015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH4) = N3.frac (-3272124269511272299079513455039124317395821015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3272124269511272299079513455039124317395821015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665757225872809996071241844726745075715551007519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH4)) = N3.frac (144665757225872809996071241844726745075715551007519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665757225872809996071241844726745075715551007519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665757225872809996071241844726745075715551007519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH4)) = q11EdgeS000G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 3 2 q11EdgeS000G016082P01AtanH4 q11EdgeS000G016082P01AtanH3 q11EdgeS000G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4488bf57d8e2eb47 : q11EdgeS000G016082P01AtanH2 = N3.frac (1224247005424212669300313578753201187522106749755106626735503237954646853813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanH2_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 2 4 = q11EdgeS000G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH2 = N3.frac (1224247005424212669300313578753201187522106749755106626735503237954646853813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4488bf57d8e2eb47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH3 = N3.frac (144665757225872809996071241844726745075715551007519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c958485479e7a80c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-246098967193370819089 : Int) * (144665757225872809996071241844726745075715551007519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-35602093441534220182317852328268789267918155939462248553971908227730191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH3) = N3.frac (-35602093441534220182317852328268789267918155939462248553971908227730191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-35602093441534220182317852328268789267918155939462248553971908227730191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224247005424212669300313578753201187522106749755106626735503237954646853813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH3)) = N3.frac (1224247005424212669300313578753201187522106749755106626735503237954646853813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224247005424212669300313578753201187522106749755106626735503237954646853813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224247005424212669300313578753201187522106749755106626735503237954646853813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH3)) = q11EdgeS000G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 2 3 q11EdgeS000G016082P01AtanH3 q11EdgeS000G016082P01AtanH2 q11EdgeS000G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_009a57a15a9d35d6 : q11EdgeS000G016082P01AtanH1 = N3.frac (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanH1_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 1 5 = q11EdgeS000G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH1 = N3.frac (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_009a57a15a9d35d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH2 = N3.frac (1224247005424212669300313578753201187522106749755106626735503237954646853813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4488bf57d8e2eb47
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246098967193370819089 : Int) * (1224247005424212669300313578753201187522106749755106626735503237954646853813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-301285923624475780909255214282768681440419181790416512309502447658169830853081046326556652836357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH2) = N3.frac (-301285923624475780909255214282768681440419181790416512309502447658169830853081046326556652836357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-301285923624475780909255214282768681440419181790416512309502447658169830853081046326556652836357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH2)) = N3.frac (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH2)) = q11EdgeS000G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 1 4 q11EdgeS000G016082P01AtanH2 q11EdgeS000G016082P01AtanH1 q11EdgeS000G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dce20d8d08a765a7 : q11EdgeS000G016082P01AtanH0 = N3.frac (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanH0_exact : hsum (-q11EdgeS000G016082P01AtanDown ^ 2) 0 6 = q11EdgeS000G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge8 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (-246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P01AtanH0 = N3.frac (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dce20d8d08a765a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P01AtanH1 = N3.frac (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_009a57a15a9d35d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246098967193370819089 : Int) * (2466763740565026669385340815411549923684683304140143532776523554587005613445786754230194653758908923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-607068008863109184675287602341893069733283958244958798133175548414052671232600509306186480860509628850651512171460831147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH1) = N3.frac (-607068008863109184675287602341893069733283958244958798133175548414052671232600509306186480860509628850651512171460831147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-607068008863109184675287602341893069733283958244958798133175548414052671232600509306186480860509628850651512171460831147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH1)) = N3.frac (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P01AtanDown ^ 2)) * q11EdgeS000G016082P01AtanH1)) = q11EdgeS000G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P01AtanDown ^ 2) 0 5 q11EdgeS000G016082P01AtanH1 q11EdgeS000G016082P01AtanH0 q11EdgeS000G016082P01AtanH1_exact hBridge33
theorem q11EdgeS000G016082P01AtanP0_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45353064db69b84b : q11EdgeS000G016082P01AtanP1 = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP1_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP1 = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45353064db69b84b
  have hBridge2 : q11EdgeS000G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP0 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246098967193370819089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (246098967193370819089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP0 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 0 q11EdgeS000G016082P01AtanP0 q11EdgeS000G016082P01AtanP1 q11EdgeS000G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6290c9afabedf63d : q11EdgeS000G016082P01AtanP2 = N3.frac (60564701653643806688885835801150766789921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP2_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP2 = N3.frac (60564701653643806688885835801150766789921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6290c9afabedf63d
  have hBridge2 : q11EdgeS000G016082P01AtanP1 = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45353064db69b84b
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246098967193370819089 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (60564701653643806688885835801150766789921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP1 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (60564701653643806688885835801150766789921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60564701653643806688885835801150766789921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (60564701653643806688885835801150766789921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP1 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 1 q11EdgeS000G016082P01AtanP1 q11EdgeS000G016082P01AtanP2 q11EdgeS000G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_40f709414cc43de8 : q11EdgeS000G016082P01AtanP3 = N3.frac (14904910525336378578728510252476652179936348414554442959601969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP3_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP3 = N3.frac (14904910525336378578728510252476652179936348414554442959601969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40f709414cc43de8
  have hBridge2 : q11EdgeS000G016082P01AtanP2 = N3.frac (60564701653643806688885835801150766789921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6290c9afabedf63d
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60564701653643806688885835801150766789921 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (14904910525336378578728510252476652179936348414554442959601969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP2 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (14904910525336378578728510252476652179936348414554442959601969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14904910525336378578728510252476652179936348414554442959601969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (14904910525336378578728510252476652179936348414554442959601969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP2 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 2 q11EdgeS000G016082P01AtanP2 q11EdgeS000G016082P01AtanP3 q11EdgeS000G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_703a00e545102676 : q11EdgeS000G016082P01AtanP4 = N3.frac (3668083086394884852478567359601138992778777893456785282424546466148385082947186241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP4_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP4 = N3.frac (3668083086394884852478567359601138992778777893456785282424546466148385082947186241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_703a00e545102676
  have hBridge2 : q11EdgeS000G016082P01AtanP3 = N3.frac (14904910525336378578728510252476652179936348414554442959601969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40f709414cc43de8
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14904910525336378578728510252476652179936348414554442959601969 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3668083086394884852478567359601138992778777893456785282424546466148385082947186241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP3 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (3668083086394884852478567359601138992778777893456785282424546466148385082947186241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3668083086394884852478567359601138992778777893456785282424546466148385082947186241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3668083086394884852478567359601138992778777893456785282424546466148385082947186241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP3 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 3 q11EdgeS000G016082P01AtanP3 q11EdgeS000G016082P01AtanP4 q11EdgeS000G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c7fdb015f3776763 : q11EdgeS000G016082P01AtanP5 = N3.frac (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP5_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP5 = N3.frac (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7fdb015f3776763
  have hBridge2 : q11EdgeS000G016082P01AtanP4 = N3.frac (3668083086394884852478567359601138992778777893456785282424546466148385082947186241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_703a00e545102676
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3668083086394884852478567359601138992778777893456785282424546466148385082947186241 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP4 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP4 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 4 q11EdgeS000G016082P01AtanP4 q11EdgeS000G016082P01AtanP5 q11EdgeS000G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f765083d3a0a9d4 : q11EdgeS000G016082P01AtanP6 = N3.frac (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanP6_exact : (q11EdgeS000G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P01AtanP6 = N3.frac (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f765083d3a0a9d4
  have hBridge2 : q11EdgeS000G016082P01AtanP5 = N3.frac (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c7fdb015f3776763
  have hBridge3 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15687541783 : Int) * (15687541783 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (246098967193370819089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P01AtanDown ^ 2) = (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanDown) := pow_two q11EdgeS000G016082P01AtanDown
  have hBridge10 : (q11EdgeS000G016082P01AtanDown ^ 2) = N3.frac (246098967193370819089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (902711459141253147181608852861377340289609954473119654579628684449852783629965483970799656550000954449 : Int) * (246098967193370819089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P01AtanP5 * (q11EdgeS000G016082P01AtanDown ^ 2)) = N3.frac (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P01AtanP5 * (q11EdgeS000G016082P01AtanDown ^ 2)) = q11EdgeS000G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P01AtanDown ^ 2) 5 q11EdgeS000G016082P01AtanP5 q11EdgeS000G016082P01AtanP6 q11EdgeS000G016082P01AtanP5_exact hBridge19
def q11EdgeS000G016082P01AtanSeries : QI := ⟨((2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Rat) / (45045 * 2 ^ 520)), ((2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P01AtanShifted : QI := ⟨((2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Rat) / (45045 * 2 ^ 520)), ((2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G016082P01AtanPositive : QI := ⟨((4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G016082P01AtanValue : QI := ⟨((213927793595 : Rat) / 137438953472), ((855711174381 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9d5ffc163d36cbd2 : q11EdgeS000G016082P01AtanSeries.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4fc2065e6a8791fa : q11EdgeS000G016082P01AtanSeries.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanSeries_exact : atser q11EdgeS000G016082P01AtanRatio = q11EdgeS000G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P01AtanRatio q11EdgeS000G016082P01AtanDown q11EdgeS000G016082P01AtanUp q11EdgeS000G016082P01AtanH0 q11EdgeS000G016082P01AtanP6 q11EdgeS000G016082P01AtanSeries
    q11EdgeS000G016082P01AtanDown_exact q11EdgeS000G016082P01AtanUp_exact q11EdgeS000G016082P01AtanH0_exact q11EdgeS000G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01AtanDown = N3.frac (15687541783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P01AtanUp = N3.frac (1960942723) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G016082P01AtanH0 = N3.frac (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dce20d8d08a765a7
  have hBridge7 : q11EdgeS000G016082P01AtanP6 = N3.frac (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f765083d3a0a9d4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15687541783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15687541783 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15687541783 : Int) * (8946888759562275153973084643388094251482697288195014513160101494864929957617122138882414962634817076296553839373398603716693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (140354691243486232268495523800546383254876923410100082827490495569214348651487022669932213650278076654964087254079261134519480532083619 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) = N3.frac (140354691243486232268495523800546383254876923410100082827490495569214348651487022669932213650278076654964087254079261134519480532083619) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15687541783 : Int) * (222156357768283160862063377707646733357098708293257933632238585525845282038956565966861969961141848484306522628534908676961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) = N3.frac (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat)) = N3.frac (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((140354691243486232268495523800546383254876923410100082827490495569214348651487022669932213650278076654964087254079261134519480532083619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) - ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat))) = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((140354691243486232268495523800546383254876923410100082827490495569214348651487022669932213650278076654964087254079261134519480532083619 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3485087144849038718198929537382818888142945846005812451051983766261516888379550562327342947159103634487413793514576367943914936961463 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2205819331927767527472022576356810665700363545153760742453832159838182419710255763778362809309887220141424449442064323558572905017840149120444249743886611971567 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) + ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat))) = N3.frac (2205819331927767527472022576356810665700363545153760742453832159838182419710255763778362809309887220141424449442064323558572905017840149120444249743886611971567) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1960942723 : Int) * 1099511627776 - (15687541783 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G016082P01AtanUp - q11EdgeS000G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2205819331927767527472022576356810665700363545153760742453832159838182419710255763778362809309887220141424449442064323558572905017840149120444249743886611971567 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) + ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P01AtanUp - q11EdgeS000G016082P01AtanDown)) = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P01AtanSeries.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5ffc163d36cbd2
  have hBridge52 : q11EdgeS000G016082P01AtanSeries.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fc2065e6a8791fa
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) - ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat))) = q11EdgeS000G016082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanH0) + ((q11EdgeS000G016082P01AtanDown * q11EdgeS000G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P01AtanUp - q11EdgeS000G016082P01AtanDown)) = q11EdgeS000G016082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9e63441bfc6c1ff : q11EdgeS000G016082P01AtanShifted.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73104740fafd6047 : q11EdgeS000G016082P01AtanShifted.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanShifted_exact : atanS q11EdgeS000G016082P01AtanReduced = q11EdgeS000G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P01AtanReduced q11EdgeS000G016082P01AtanRatio q11EdgeS000G016082P01AtanIndex q11EdgeS000G016082P01AtanSeries q11EdgeS000G016082P01AtanShifted
    q11EdgeS000G016082P01AtanIndex_exact q11EdgeS000G016082P01AtanRatio_exact q11EdgeS000G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01AtanSeries.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d5ffc163d36cbd2
  have hBridge5 : q11EdgeS000G016082P01AtanSeries.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fc2065e6a8791fa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P01AtanSeries.lo) = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P01AtanSeries.hi) = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P01AtanShifted.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e63441bfc6c1ff
  have hBridge17 : q11EdgeS000G016082P01AtanShifted.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73104740fafd6047
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P01AtanSeries.lo) = q11EdgeS000G016082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P01AtanSeries.hi) = q11EdgeS000G016082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e6a0fab19dec2438 : q11EdgeS000G016082P01AtanPositive.lo = N3.frac (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9106c9949627c9f : q11EdgeS000G016082P01AtanPositive.hi = N3.frac (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P01AtanPositive_exact : atanP q11EdgeS000G016082P01AtanMagnitude = q11EdgeS000G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P01AtanMagnitude q11EdgeS000G016082P01AtanReduced q11EdgeS000G016082P01AtanShifted q11EdgeS000G016082P01AtanPositive
    q11EdgeS000G016082P01AtanReduced_exact q11EdgeS000G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01AtanMagnitude = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt7 : (1 : Int) * 72455697325000000000 < (5078289690531842468543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5005833993206842468542 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P01AtanShifted.lo = N3.frac (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9e63441bfc6c1ff
  have hBridge24 : q11EdgeS000G016082P01AtanShifted.hi = N3.frac (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73104740fafd6047
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2205819332068386690921006446419394712916396721396206345790175785328633144956580633753499151668206408553919445282958727670936666346165603184917790555508452949487 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P01AtanShifted.hi) = N3.frac (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2205819331927767527471998424702896861862046426572066679518937329223469599429969973530862616997850749856027520955440510970385907240251093106214398413373469032977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P01AtanShifted.lo) = N3.frac (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P01AtanPositive.lo = N3.frac (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6a0fab19dec2438
  have hBridge46 : q11EdgeS000G016082P01AtanPositive.hi = N3.frac (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9106c9949627c9f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P01AtanShifted.hi) = q11EdgeS000G016082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P01AtanShifted.lo) = q11EdgeS000G016082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P01AtanValue_exact : atanI q11EdgeS000G016082P01AtanArgument = q11EdgeS000G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P01AtanArgument q11EdgeS000G016082P01AtanMagnitude q11EdgeS000G016082P01AtanPositive q11EdgeS000G016082P01AtanValue
    q11EdgeS000G016082P01AtanMagnitude_exact q11EdgeS000G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01AtanArgument = N3.frac (5078289690531842468543) (72455697325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72455697325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72455697324999999999 rfl
  have hInt7 : (0 : Int) * 72455697325000000000 ≤ (5078289690531842468543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078289690531842468543 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P01AtanPositive.lo = N3.frac (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6a0fab19dec2438
  have hBridge10 : q11EdgeS000G016082P01AtanPositive.hi = N3.frac (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9106c9949627c9f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711422348760 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 571185763977491466918259765001574850455290679682231902746241922136900412241111506929904462616793806433900928250933553147761128405873273809902698460378445760112748749737951232 rfl
  have hInt13 : (4590201930819579193067786199052934375969237760574696195179886181343117311586517268507074675569255149577541674608083521567765587462480064650556080961360416102457073820696780557 : Int) * 1099511627776 < ((1711422348760 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2377811834676142743776622832870409225776682139597965166099255271380906524939859799564433563559613248743332885479585314824442698016314876791840972044890392639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P01AtanPositive.lo) = N3.frac (1711422348760) 1099511627776 := root129_rdn_cert (1711422348760 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711422348762 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 571185780190283713827208665568975635430863581025478076392090905943202249596384645713397229418096216573683039245803934339381466055408193142364944219188487865878453218101428223 rfl
  have hInt17 : (4590201930822261290774048216269005621879553266528688906436886012329951866753563713905790047967836162319918835097385322634601592482096909747228306761221429027945612424687968499 : Int) * 1099511627776 ≤ (1711422348762 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2377811818463350496867673932303008440801109238254718992453406287574604687584586660780940796758310838603550774484714933632822360366779957459378726286080350534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G016082P01AtanPositive.hi) = N3.frac (1711422348762) 1099511627776 := root129_rup_cert (1711422348762 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P01AtanValue.lo = N3.frac (213927793595) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G016082P01AtanValue.hi = N3.frac (855711174381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711422348760 : Int) * 137438953472 = (213927793595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P01AtanPositive.lo) = q11EdgeS000G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711422348762 : Int) * 549755813888 = (855711174381 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P01AtanPositive.hi) = q11EdgeS000G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P01 : EV := ⟨⟨((-300537481237 : Rat) / 549755813888), ((-601074962471 : Rat) / 1099511627776)⟩, ⟨((1558283755591 : Rat) / 2199023255552), ((1558283755593 : Rat) / 2199023255552)⟩, ⟨((213927793595 : Rat) / 137438953472), ((855711174381 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G016082P01AtU_exact : edge q11EdgeS000G016082P01U q11EdgeS000G016082Y = q11EdgeS000G016082P01 := by
  refine q11Edge082_exact q11EdgeS000G016082P01U q11EdgeS000G016082Y q11EdgeS000G016082P01LogArgument q11EdgeS000G016082P01AtanArgument q11EdgeS000G016082P01LogValue q11EdgeS000G016082P01AtanValue q11EdgeS000G016082P01
    q11EdgeS000G016082P01LogArgument_exact q11EdgeS000G016082P01AtanArgument_exact q11EdgeS000G016082P01LogValue_exact q11EdgeS000G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P01U = N3.frac (5078289690531842468543) (2500400436915760722500) := rfl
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
  have hInt17 : 0 < (2500400436915760722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500400436915760722499 rfl
  have hInt18 : (0 : Int) * 2500400436915760722500 ≤ (5078289690531842468543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078289690531842468543 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P01LogValue.lo = N3.frac (1558283755591) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082P01LogValue.hi = N3.frac (1558283755593) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558283755591 : Int) * (2199023255552 : Int) = (1558283755591 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) = N3.frac (1558283755591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558283755593 : Int) * (2199023255552 : Int) = (1558283755593 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) = N3.frac (1558283755593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P01AtanValue.lo = N3.frac (213927793595) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G016082P01AtanValue.hi = N3.frac (855711174381) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558283755591 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640739499961 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640739499961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078289690531842468543 : Int) * (-640739499961 : Int) * (5498438708970139345970601656320000 : Int) = (-3253860796968474179442265692226823 : Int) * 2500400436915760722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3253860796968474179442265692226823) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073913810345730341009883136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (213927793595 : Int) * (1073913810345730341009883136 : Int) = (48438398319138730104296875 : Int) * 1000160174766304289 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.lo) = N3.frac (48438398319138730104296875) (1073913810345730341009883136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073913810345730341009883136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3253860796968474179442265692226823 : Int) * 1073913810345730341009883136 + (48438398319138730104296875 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (-3005856197574483881308265692226823 : Int) * 5498438708970139345970601656320000 * 1073913810345730341009883136 := rfl
  have hBridge57 : ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.lo)) = N3.frac (-3005856197574483881308265692226823) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558283755593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640739499959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640739499959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500400436915760722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078289690531842468543 : Int) * (-640739499959 : Int) * (5498438708970139345970601656320000 : Int) = (-3253860796958317600061202007289737 : Int) * 2500400436915760722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3253860796958317600061202007289737) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (855711174381 : Int) * (4295655241382921364039532544 : Int) = (193753593276781344471328125 : Int) * 1000160174766304289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.hi) = N3.frac (193753593276781344471328125) (4295655241382921364039532544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295655241382921364039532544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5498438708970139345970601656320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3253860796958317600061202007289737 : Int) * 4295655241382921364039532544 + (193753593276781344471328125 : Int) * 5498438708970139345970601656320000) * (5498438708970139345970601656320000 : Int) = (-3005856197564037479137902007289737 : Int) * 5498438708970139345970601656320000 * 4295655241382921364039532544 := rfl
  have hBridge77 : ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.hi)) = N3.frac (-3005856197564037479137902007289737) (5498438708970139345970601656320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-601074962474 : Int) * 5498438708970139345970601656320000 ≤ (-3005856197574483881308265692226823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4116879225504701975936657996644352 rfl
  have hInt80 : (-3005856197574483881308265692226823 : Int) * 1099511627776 < ((-601074962474 : Int)+1) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1381559483465437370033943659675647 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.lo))) = N3.frac (-601074962474) 1099511627776 := root129_rdn_cert (-601074962474 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5498438708970139345970601656320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-601074962471 : Int)-1) * 5498438708970139345970601656320000 < (-3005856197564037479137902007289737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4605942462303737775088494694105087 rfl
  have hInt84 : (-3005856197564037479137902007289737 : Int) * 1099511627776 ≤ (-601074962471 : Int) * 5498438708970139345970601656320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892496246666401570882106962214912 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.hi))) = N3.frac (-601074962471) 1099511627776 := root129_rup_cert (-601074962471 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P01.g.lo = N3.frac (-300537481237) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-601074962474 : Int) * 549755813888 = (-300537481237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.lo))) = q11EdgeS000G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P01.g.hi = N3.frac (-601074962471) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-601074962471 : Int) * 1099511627776 = (-601074962471 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P01AtanValue.hi))) = q11EdgeS000G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P01.l.lo = N3.frac (1558283755591) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558283755591 : Int) * 2199023255552 = (1558283755591 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.lo) = q11EdgeS000G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P01.l.hi = N3.frac (1558283755593) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558283755593 : Int) * 2199023255552 = (1558283755593 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P01LogValue.hi) = q11EdgeS000G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P01.a.lo = N3.frac (213927793595) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213927793595 : Int) * 137438953472 = (213927793595 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G016082P01AtanValue.lo = q11EdgeS000G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P01.a.hi = N3.frac (855711174381) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (855711174381 : Int) * 549755813888 = (855711174381 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G016082P01AtanValue.hi = q11EdgeS000G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P01_exact : edge (q11EdgeS000G016082X - pinnedEdge 1) q11EdgeS000G016082Y = q11EdgeS000G016082P01 := by
  rw [q11EdgeS000G016082P01U_exact]
  exact q11EdgeS000G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
