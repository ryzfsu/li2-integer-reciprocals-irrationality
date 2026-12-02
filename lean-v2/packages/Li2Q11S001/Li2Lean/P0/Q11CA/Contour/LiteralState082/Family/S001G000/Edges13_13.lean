/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082F04U : Rat := ((8638249871036420223941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082F04LogArgument : Rat := ((74627272361629247371627220155933912589571481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082F04AtanArgument : Rat := ((8638249871036420223941 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082F04U_exact : q11EdgeS001G000082X + frequencyEdge 4 = q11EdgeS001G000082F04U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 2 + (9 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (8638249871036420223941 : Int) * 1251206922395609045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G000082X + frequencyEdge 4) = N3.frac (8638249871036420223941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082F04U = N3.frac (8638249871036420223941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8638249871036420223941 : Int) * 1251206922395609045000 = (8638249871036420223941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X + frequencyEdge 4) = q11EdgeS001G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082F04LogArgument_exact : q11EdgeS001G000082F04U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082F04LogArgument := by
  have hBridge1 : q11EdgeS001G000082F04U = N3.frac (8638249871036420223941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8638249871036420223941 : Int) * (8638249871036420223941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (74619360834460730630521595155933912589571481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082F04U * q11EdgeS001G000082F04U) = N3.frac (74619360834460730630521595155933912589571481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04U ^ 2) = (q11EdgeS001G000082F04U * q11EdgeS001G000082F04U) := pow_two q11EdgeS001G000082F04U
  have hBridge8 : (q11EdgeS001G000082F04U ^ 2) = N3.frac (74619360834460730630521595155933912589571481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74619360834460730630521595155933912589571481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082F04U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082F04LogArgument = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 = (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082F04U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082F04AtanArgument_exact : q11EdgeS001G000082F04U / q11EdgeS001G000082Y = q11EdgeS001G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G000082F04U = N3.frac (8638249871036420223941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8638249871036420223941 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (8638249871036420223941 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082F04U / q11EdgeS001G000082Y) = N3.frac (8638249871036420223941) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082F04AtanArgument = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8638249871036420223941 : Int) * 88946765925000000000 = (8638249871036420223941 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082F04U / q11EdgeS001G000082Y) = q11EdgeS001G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082F04LogK : Int := 6
def q11EdgeS001G000082F04LogDown : Rat := ((818953312677 : Rat) / 1099511627776)
def q11EdgeS001G000082F04LogUp : Rat := ((409476656339 : Rat) / 549755813888)
def q11EdgeS001G000082F04LogY : Rat := ((-280558315099 : Rat) / 1918464940453)
theorem q11EdgeS001G000082F04LogK_exact : logRed q11EdgeS001G000082F04LogArgument = q11EdgeS001G000082F04LogK := by
  have hBridge1 : q11EdgeS001G000082F04LogArgument = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-190765305154273463299349219863644376613079 : Int) * 74627272361629247371627220155933912589571481 + (9093659382780436675510851920017868450688910 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082F04LogArgument.num = (74627272361629247371627220155933912589571481 : Int) ∧ q11EdgeS001G000082F04LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (-190765305154273463299349219863644376613079) (9093659382780436675510851920017868450688910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74627272361629247371627220155933912589571481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74627272361629247371627220155933912589571481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74627272361629247371627220155933912589571481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50096600404822132325636015887545984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74627272361629247371627220155933912589571481 : Int) * 1 * (50096600404822132325636015887545984800000000 : Int) = (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082F04LogArgument / pow2z (5 : Int)) = N3.frac (74627272361629247371627220155933912589571481) (50096600404822132325636015887545984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50096600404822132325636015887545984800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50096600404822132325636015887545984799999999 rfl
  have hInt41 : (4 : Int) * 50096600404822132325636015887545984800000000 < (74627272361629247371627220155933912589571481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23495415465599212812337596917617798568714442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74627272361629247371627220155933912589571481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G000082F04LogDown_exact : rdn (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK) = q11EdgeS001G000082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogArgument = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100193200809644264651272031775091969600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74627272361629247371627220155933912589571481 : Int) * 1 * (100193200809644264651272031775091969600000000 : Int) = (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK) = N3.frac (74627272361629247371627220155933912589571481) (100193200809644264651272031775091969600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100193200809644264651272031775091969600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818953312677 : Int) * 100193200809644264651272031775091969600000000 ≤ (74627272361629247371627220155933912589571481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47820474894691827428839656579659857417056256 rfl
  have hInt18 : (74627272361629247371627220155933912589571481 : Int) * 1099511627776 < ((818953312677 : Int)+1) * 100193200809644264651272031775091969600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52372725914952437222432375195432112182943743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK)) = N3.frac (818953312677) 1099511627776 := root129_rdn_cert (818953312677 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F04LogDown = N3.frac (818953312677) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818953312677 : Int) * 1099511627776 = (818953312677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK)) = q11EdgeS001G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F04LogUp_exact : rup (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK) = q11EdgeS001G000082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogArgument = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100193200809644264651272031775091969600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74627272361629247371627220155933912589571481 : Int) * 1 * (100193200809644264651272031775091969600000000 : Int) = (74627272361629247371627220155933912589571481 : Int) * 1565518762650691635176125496485812025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK) = N3.frac (74627272361629247371627220155933912589571481) (100193200809644264651272031775091969600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100193200809644264651272031775091969600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818953312678 : Int)-1) * 100193200809644264651272031775091969600000000 < (74627272361629247371627220155933912589571481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47820474894691827428839656579659857417056255 rfl
  have hInt18 : (74627272361629247371627220155933912589571481 : Int) * 1099511627776 ≤ (818953312678 : Int) * 100193200809644264651272031775091969600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52372725914952437222432375195432112182943744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK)) = N3.frac (818953312678) 1099511627776 := root129_rup_cert (818953312678 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F04LogUp = N3.frac (409476656339) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818953312678 : Int) * 549755813888 = (409476656339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082F04LogArgument / pow2z q11EdgeS001G000082F04LogK)) = q11EdgeS001G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F04LogY_exact : logCoordinate q11EdgeS001G000082F04LogDown = q11EdgeS001G000082F04LogY := by
  have hBridge1 : q11EdgeS001G000082F04LogDown = N3.frac (818953312677) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818953312677 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280558315099 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082F04LogDown - (1 : Rat)) = N3.frac (-280558315099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818953312677 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918464940453 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082F04LogDown + (1 : Rat)) = N3.frac (1918464940453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280558315099 : Int) * 1099511627776 * (1918464940453 : Int) = (-280558315099 : Int) * 1099511627776 * (1918464940453 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082F04LogDown - (1 : Rat)) / (q11EdgeS001G000082F04LogDown + (1 : Rat))) = N3.frac (-280558315099) (1918464940453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082F04LogDown = ((q11EdgeS001G000082F04LogDown - (1 : Rat)) / (q11EdgeS001G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082F04LogDown = N3.frac (-280558315099) (1918464940453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt23 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280558315099 : Int) * 1918464940453 = (-280558315099 : Int) * 1918464940453 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082F04LogDown = q11EdgeS001G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082F04LogH0 : Rat := ((2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812 : Rat) / 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785)
def q11EdgeS001G000082F04LogH1 : Rat := ((214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427 : Rat) / 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865)
def q11EdgeS001G000082F04LogH2 : Rat := ((35087397036287106017191974809789406964646967473833900524249836752811885963872 : Rat) / 172753335225843872978215551278268235579977268945645714157018851833450408899985)
def q11EdgeS001G000082F04LogH3 : Rat := ((1363765091289705275960815307345631265960087899691775 : Rat) / 9387473033867429712863237333095883374678659919800933)
def q11EdgeS001G000082F04LogH4 : Rat := ((41194001718761369136715508 : Rat) / 364370265046985950748675691)
def q11EdgeS001G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F04LogP1 : Rat := ((78712968171189771379801 : Rat) / 3680507727747332835845209)
def q11EdgeS001G000082F04LogP2 : Rat := ((6195731358318734022397121743804533575390799601 : Rat) / 13546137134007835083496734968392328101989408253681)
def q11EdgeS001G000082F04LogP3 : Rat := ((487684405204584879666703915037076092396129603439593643669082450259401 : Rat) / 49856662402840944582457590556498769287150726968440321546037186676320464329)
def q11EdgeS001G000082F04LogP4 : Rat := ((38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201 : Rat) / 183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761)
def q11EdgeS001G000082F04LogP5 : Rat := ((3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001 : Rat) / 675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049)
def q11EdgeS001G000082F04LogP6 : Rat := ((237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801 : Rat) / 2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241)
theorem q11EdgeS001G000082F04LogH6_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 6 0 = q11EdgeS001G000082F04LogH6 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082F04LogH5_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 5 1 = q11EdgeS001G000082F04LogH5 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680507727747332835845209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH6)) = q11EdgeS001G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 5 0 q11EdgeS001G000082F04LogH6 q11EdgeS001G000082F04LogH5 q11EdgeS001G000082F04LogH6_exact hBridge32
theorem q11EdgeS001G000082F04LogH4_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 4 2 = q11EdgeS001G000082F04LogH4 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH4 = N3.frac (41194001718761369136715508) (364370265046985950748675691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40485585005220661194297299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (1 : Int) * (40485585005220661194297299 : Int) = (78712968171189771379801 : Int) * 3680507727747332835845209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH5) = N3.frac (78712968171189771379801) (40485585005220661194297299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40485585005220661194297299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364370265046985950748675691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40485585005220661194297299 + (78712968171189771379801 : Int) * 9) * (364370265046985950748675691 : Int) = (41194001718761369136715508 : Int) * 9 * 40485585005220661194297299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH5)) = N3.frac (41194001718761369136715508) (364370265046985950748675691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364370265046985950748675691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364370265046985950748675691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41194001718761369136715508 : Int) * 364370265046985950748675691 = (41194001718761369136715508 : Int) * 364370265046985950748675691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH5)) = q11EdgeS001G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 4 1 q11EdgeS001G000082F04LogH5 q11EdgeS001G000082F04LogH4 q11EdgeS001G000082F04LogH5_exact hBridge32
theorem q11EdgeS001G000082F04LogH3_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 3 3 = q11EdgeS001G000082F04LogH3 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH3 = N3.frac (1363765091289705275960815307345631265960087899691775) (9387473033867429712863237333095883374678659919800933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH4 = N3.frac (41194001718761369136715508) (364370265046985950748675691) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364370265046985950748675691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1341067576266775673266176761870840482096951417114419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (41194001718761369136715508 : Int) * (1341067576266775673266176761870840482096951417114419 : Int) = (3242502146132800384948363639255826266162354653908 : Int) * 3680507727747332835845209 * 364370265046985950748675691 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH4) = N3.frac (3242502146132800384948363639255826266162354653908) (1341067576266775673266176761870840482096951417114419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341067576266775673266176761870840482096951417114419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9387473033867429712863237333095883374678659919800933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1341067576266775673266176761870840482096951417114419 + (3242502146132800384948363639255826266162354653908 : Int) * 7) * (9387473033867429712863237333095883374678659919800933 : Int) = (1363765091289705275960815307345631265960087899691775 : Int) * 7 * 1341067576266775673266176761870840482096951417114419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH4)) = N3.frac (1363765091289705275960815307345631265960087899691775) (9387473033867429712863237333095883374678659919800933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9387473033867429712863237333095883374678659919800933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9387473033867429712863237333095883374678659919800933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1363765091289705275960815307345631265960087899691775 : Int) * 9387473033867429712863237333095883374678659919800933 = (1363765091289705275960815307345631265960087899691775 : Int) * 9387473033867429712863237333095883374678659919800933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH4)) = q11EdgeS001G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 3 2 q11EdgeS001G000082F04LogH4 q11EdgeS001G000082F04LogH3 q11EdgeS001G000082F04LogH4_exact hBridge32
theorem q11EdgeS001G000082F04LogH2_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 2 4 = q11EdgeS001G000082F04LogH2 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH2 = N3.frac (35087397036287106017191974809789406964646967473833900524249836752811885963872) (172753335225843872978215551278268235579977268945645714157018851833450408899985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH3 = N3.frac (1363765091289705275960815307345631265960087899691775) (9387473033867429712863237333095883374678659919800933) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9387473033867429712863237333095883374678659919800933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34550667045168774595643110255653647115995453789129142831403770366690081779997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (1363765091289705275960815307345631265960087899691775 : Int) * (34550667045168774595643110255653647115995453789129142831403770366690081779997 : Int) = (107345998223666284309772910827151969730302736940951538569213277224360836775 : Int) * 3680507727747332835845209 * 9387473033867429712863237333095883374678659919800933 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH3) = N3.frac (107345998223666284309772910827151969730302736940951538569213277224360836775) (34550667045168774595643110255653647115995453789129142831403770366690081779997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34550667045168774595643110255653647115995453789129142831403770366690081779997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172753335225843872978215551278268235579977268945645714157018851833450408899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34550667045168774595643110255653647115995453789129142831403770366690081779997 + (107345998223666284309772910827151969730302736940951538569213277224360836775 : Int) * 5) * (172753335225843872978215551278268235579977268945645714157018851833450408899985 : Int) = (35087397036287106017191974809789406964646967473833900524249836752811885963872 : Int) * 5 * 34550667045168774595643110255653647115995453789129142831403770366690081779997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH3)) = N3.frac (35087397036287106017191974809789406964646967473833900524249836752811885963872) (172753335225843872978215551278268235579977268945645714157018851833450408899985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172753335225843872978215551278268235579977268945645714157018851833450408899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172753335225843872978215551278268235579977268945645714157018851833450408899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35087397036287106017191974809789406964646967473833900524249836752811885963872 : Int) * 172753335225843872978215551278268235579977268945645714157018851833450408899985 = (35087397036287106017191974809789406964646967473833900524249836752811885963872 : Int) * 172753335225843872978215551278268235579977268945645714157018851833450408899985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH3)) = q11EdgeS001G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 2 3 q11EdgeS001G000082F04LogH3 q11EdgeS001G000082F04LogH2 q11EdgeS001G000082F04LogH3_exact hBridge32
theorem q11EdgeS001G000082F04LogH1_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 1 5 = q11EdgeS001G000082F04LogH1 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH1 = N3.frac (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427) (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH2 = N3.frac (35087397036287106017191974809789406964646967473833900524249836752811885963872) (172753335225843872978215551278268235579977268945645714157018851833450408899985) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172753335225843872978215551278268235579977268945645714157018851833450408899985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (35087397036287106017191974809789406964646967473833900524249836752811885963872 : Int) * (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) = (2761833166127165291698136214174455060308380243301474661550417440642004643405768504884069054276549472 : Int) * 3680507727747332835845209 * 172753335225843872978215551278268235579977268945645714157018851833450408899985 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH2) = N3.frac (2761833166127165291698136214174455060308380243301474661550417440642004643405768504884069054276549472) (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 + (2761833166127165291698136214174455060308380243301474661550417440642004643405768504884069054276549472 : Int) * 3) * (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) = (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427 : Int) * 3 * 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH2)) = N3.frac (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427) (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427 : Int) * 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 = (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427 : Int) * 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH2)) = q11EdgeS001G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 1 4 q11EdgeS001G000082F04LogH2 q11EdgeS001G000082F04LogH1 q11EdgeS001G000082F04LogH2_exact hBridge32
theorem q11EdgeS001G000082F04LogH0_exact : hsum (q11EdgeS001G000082F04LogY ^ 2) 0 6 = q11EdgeS001G000082F04LogH0 := by
  have hBridge1 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt2 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge6 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge8 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F04LogH0 = N3.frac (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812) (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F04LogH1 = N3.frac (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427) (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865) := rfl
  have hInt19 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78712968171189771379801 : Int) * (214701828263741800127690396122281442875202822611832238902338769251484387687999618951060338442084023427 : Int) * (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) = (16899818174420160769008545507264952401399256110748994509006236768156636000515728629373902130470152411635229669868719398598027 : Int) * 3680507727747332835845209 * 635819985292843904507976779724320963444683327105592292722365055432527149133781551338528808163422421865 := rfl
  have hBridge23 : ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH1) = N3.frac (16899818174420160769008545507264952401399256110748994509006236768156636000515728629373902130470152411635229669868719398598027) (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 + (16899818174420160769008545507264952401399256110748994509006236768156636000515728629373902130470152411635229669868719398598027 : Int) * 1) * (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) = (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812 : Int) * 1 * 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH1)) = N3.frac (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812) (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812 : Int) * 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 = (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812 : Int) * 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F04LogY ^ 2) * q11EdgeS001G000082F04LogH1)) = q11EdgeS001G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 0 5 q11EdgeS001G000082F04LogH1 q11EdgeS001G000082F04LogH0 q11EdgeS001G000082F04LogH1_exact hBridge32
theorem q11EdgeS001G000082F04LogP0_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F04LogP0 := by
  have hBridge1 : q11EdgeS001G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082F04LogP1_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F04LogP1 := by
  have hBridge1 : q11EdgeS001G000082F04LogP1 = N3.frac (78712968171189771379801) (3680507727747332835845209) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78712968171189771379801 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP0 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78712968171189771379801 : Int) * 3680507727747332835845209 = (78712968171189771379801 : Int) * 3680507727747332835845209 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP0 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 0 q11EdgeS001G000082F04LogP0 q11EdgeS001G000082F04LogP1 q11EdgeS001G000082F04LogP0_exact hBridge19
theorem q11EdgeS001G000082F04LogP2_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F04LogP2 := by
  have hBridge1 : q11EdgeS001G000082F04LogP2 = N3.frac (6195731358318734022397121743804533575390799601) (13546137134007835083496734968392328101989408253681) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP1 = N3.frac (78712968171189771379801) (3680507727747332835845209) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13546137134007835083496734968392328101989408253681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78712968171189771379801 : Int) * (78712968171189771379801 : Int) * (13546137134007835083496734968392328101989408253681 : Int) = (6195731358318734022397121743804533575390799601 : Int) * 3680507727747332835845209 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP1 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (6195731358318734022397121743804533575390799601) (13546137134007835083496734968392328101989408253681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13546137134007835083496734968392328101989408253681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13546137134007835083496734968392328101989408253681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6195731358318734022397121743804533575390799601 : Int) * 13546137134007835083496734968392328101989408253681 = (6195731358318734022397121743804533575390799601 : Int) * 13546137134007835083496734968392328101989408253681 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP1 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 1 q11EdgeS001G000082F04LogP1 q11EdgeS001G000082F04LogP2 q11EdgeS001G000082F04LogP1_exact hBridge19
theorem q11EdgeS001G000082F04LogP3_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F04LogP3 := by
  have hBridge1 : q11EdgeS001G000082F04LogP3 = N3.frac (487684405204584879666703915037076092396129603439593643669082450259401) (49856662402840944582457590556498769287150726968440321546037186676320464329) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP2 = N3.frac (6195731358318734022397121743804533575390799601) (13546137134007835083496734968392328101989408253681) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (13546137134007835083496734968392328101989408253681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49856662402840944582457590556498769287150726968440321546037186676320464329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6195731358318734022397121743804533575390799601 : Int) * (78712968171189771379801 : Int) * (49856662402840944582457590556498769287150726968440321546037186676320464329 : Int) = (487684405204584879666703915037076092396129603439593643669082450259401 : Int) * 13546137134007835083496734968392328101989408253681 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP2 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (487684405204584879666703915037076092396129603439593643669082450259401) (49856662402840944582457590556498769287150726968440321546037186676320464329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49856662402840944582457590556498769287150726968440321546037186676320464329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49856662402840944582457590556498769287150726968440321546037186676320464329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487684405204584879666703915037076092396129603439593643669082450259401 : Int) * 49856662402840944582457590556498769287150726968440321546037186676320464329 = (487684405204584879666703915037076092396129603439593643669082450259401 : Int) * 49856662402840944582457590556498769287150726968440321546037186676320464329 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP2 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 2 q11EdgeS001G000082F04LogP2 q11EdgeS001G000082F04LogP3 q11EdgeS001G000082F04LogP2_exact hBridge19
theorem q11EdgeS001G000082F04LogP4_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F04LogP4 := by
  have hBridge1 : q11EdgeS001G000082F04LogP4 = N3.frac (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201) (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP3 = N3.frac (487684405204584879666703915037076092396129603439593643669082450259401) (49856662402840944582457590556498769287150726968440321546037186676320464329) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (49856662402840944582457590556498769287150726968440321546037186676320464329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487684405204584879666703915037076092396129603439593643669082450259401 : Int) * (78712968171189771379801 : Int) * (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 : Int) = (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201 : Int) * 49856662402840944582457590556498769287150726968440321546037186676320464329 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP3 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201) (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201 : Int) * 183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 = (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201 : Int) * 183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP3 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 3 q11EdgeS001G000082F04LogP3 q11EdgeS001G000082F04LogP4 q11EdgeS001G000082F04LogP3_exact hBridge19
theorem q11EdgeS001G000082F04LogP5_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F04LogP5 := by
  have hBridge1 : q11EdgeS001G000082F04LogP5 = N3.frac (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001) (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP4 = N3.frac (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201) (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38387087064454104918956234411100230696635919201258229474415157205356752511354931478141759201 : Int) * (78712968171189771379801 : Int) * (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 : Int) = (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001 : Int) * 183497831253346004187006285634724664774800383003056938736613291611118946358955714672014086050049761 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP4 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001) (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001 : Int) * 675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 = (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001 : Int) * 675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP4 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 4 q11EdgeS001G000082F04LogP4 q11EdgeS001G000082F04LogP5 q11EdgeS001G000082F04LogP4_exact hBridge19
theorem q11EdgeS001G000082F04LogP6_exact : (q11EdgeS001G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F04LogP6 := by
  have hBridge1 : q11EdgeS001G000082F04LogP6 = N3.frac (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801) (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241) := rfl
  have hBridge2 : q11EdgeS001G000082F04LogP5 = N3.frac (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001) (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049) := rfl
  have hBridge3 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hInt4 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge8 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge10 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge9.trans hBridge8
  have hInt11 : (675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3021561562289066556454859187854256133799985952313776773607215051967873422536573915555390571480912161486051257299001 : Int) * (78712968171189771379801 : Int) * (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 : Int) = (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801 : Int) * 675365185952816017616859678276979828680251478370926733619475450195712842841288446795148649778445036824939240435478943445049 * 3680507727747332835845209 := rfl
  have hBridge15 : (q11EdgeS001G000082F04LogP5 * (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801) (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801 : Int) * 2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 = (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801 : Int) * 2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 := rfl
  have hBridge19 : (q11EdgeS001G000082F04LogP5 * (q11EdgeS001G000082F04LogY ^ 2)) = q11EdgeS001G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04LogY ^ 2) 5 q11EdgeS001G000082F04LogP5 q11EdgeS001G000082F04LogP6 q11EdgeS001G000082F04LogP5_exact hBridge19
def q11EdgeS001G000082F04LogPositive : QI := ⟨((4248830441011 : Rat) / 1099511627776), ((1062207610269 : Rat) / 274877906944)⟩
theorem q11EdgeS001G000082F04LogPositive_exact : logPos q11EdgeS001G000082F04LogArgument q11EdgeS001G000082F04LogK = q11EdgeS001G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082F04LogArgument q11EdgeS001G000082F04LogK q11EdgeS001G000082F04LogDown q11EdgeS001G000082F04LogUp q11EdgeS001G000082F04LogY q11EdgeS001G000082F04LogH0 q11EdgeS001G000082F04LogP6 q11EdgeS001G000082F04LogPositive
    q11EdgeS001G000082F04LogDown_exact q11EdgeS001G000082F04LogUp_exact q11EdgeS001G000082F04LogY_exact q11EdgeS001G000082F04LogH0_exact q11EdgeS001G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04LogDown = N3.frac (818953312677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082F04LogUp = N3.frac (409476656339) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082F04LogY = N3.frac (-280558315099) (1918464940453) := rfl
  have hBridge7 : q11EdgeS001G000082F04LogH0 = N3.frac (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812) (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785) := rfl
  have hBridge8 : q11EdgeS001G000082F04LogP6 = N3.frac (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801) (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818953312677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818953312676 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918464940453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918464940452 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280558315099 : Int) * 1 < (0 : Int) * 1918464940453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280558315098 rfl
  have hBridge16 : q11EdgeS001G000082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082F04LogY) = N3.frac (280558315099) (1918464940453) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280558315099) (1918464940453))
  have hInt18 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280558315099 : Int) * (2357040187500927661811427330737000058778470628666010126500488671696301636445580196774563973612782205010049697778803258435692812 : Int) * (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) = (-661287223625891304297295738175851750388751683674595091101848950931250957350848431212552542777188471287269539571075204983329033777465368388 : Int) * 1918464940453 * 2340140369326507501042418785229735106377071372555261131991482434928145000445064468145190071482312052598414468108934539037094785 := rfl
  have hBridge22 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0) = N3.frac (-661287223625891304297295738175851750388751683674595091101848950931250957350848431212552542777188471287269539571075204983329033777465368388) (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-661287223625891304297295738175851750388751683674595091101848950931250957350848431212552542777188471287269539571075204983329033777465368388 : Int) * (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) = (-1322574447251782608594591476351703500777503367349190182203697901862501914701696862425105085554376942574539079142150409966658067554930736776 : Int) * 1 * 4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) = N3.frac (-1322574447251782608594591476351703500777503367349190182203697901862501914701696862425105085554376942574539079142150409966658067554930736776) (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4768702951794013673020149709056590937651391640435031401462845094551941848848023624275526765588911860015052148610180487113460960252927135576102824194919973909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280558315099 : Int) * (237836079079749735666361167220293735137730075991723125993268793648328278823099055958218781761792711027091763297070086420809813292188878801 : Int) * (4768702951794013673020149709056590937651391640435031401462845094551941848848023624275526765588911860015052148610180487113460960252927135576102824194919973909173 : Int) = (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 1918464940453 * 2485686785950853789897465075506169666278653380869603705100242601327669793353945372536330797804391467591616667120942088682462028250446858194161420241 := rfl
  have hBridge32 : ((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) = N3.frac (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299) (4768702951794013673020149709056590937651391640435031401462845094551941848848023624275526765588911860015052148610180487113460960252927135576102824194919973909173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918464940453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280558315099 : Int) * (-280558315099 : Int) * (3680507727747332835845209 : Int) = (78712968171189771379801 : Int) * 1918464940453 * 1918464940453 := rfl
  have hBridge37 : (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) = N3.frac (78712968171189771379801) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082F04LogY ^ 2) = (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogY) := pow_two q11EdgeS001G000082F04LogY
  have hBridge39 : (q11EdgeS001G000082F04LogY ^ 2) = N3.frac (78712968171189771379801) (3680507727747332835845209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680507727747332835845209 - (78712968171189771379801 : Int) * 1) * (3680507727747332835845209 : Int) = (3601794759576143064465408 : Int) * 1 * 3680507727747332835845209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2)) = N3.frac (3601794759576143064465408) (3680507727747332835845209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4768702951794013673020149709056590937651391640435031401462845094551941848848023624275526765588911860015052148610180487113460960252927135576102824194919973909173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680507727747332835845209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4666717358656253708089963582124289646152535338686714403914799569870216142125168789226272964732741129602215586489524340714121773618114220754086528011072622821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3601794759576143064465408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 3680507727747332835845209 * (4666717358656253708089963582124289646152535338686714403914799569870216142125168789226272964732741129602215586489524340714121773618114220754086528011072622821376 : Int) = (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 4768702951794013673020149709056590937651391640435031401462845094551941848848023624275526765588911860015052148610180487113460960252927135576102824194919973909173 * (3601794759576143064465408 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))) = N3.frac (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299) (4666717358656253708089963582124289646152535338686714403914799569870216142125168789226272964732741129602215586489524340714121773618114220754086528011072622821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4666717358656253708089963582124289646152535338686714403914799569870216142125168789226272964732741129602215586489524340714121773618114220754086528011072622821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * (2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 : Int) = (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 1 * 4666717358656253708089963582124289646152535338686714403914799569870216142125168789226272964732741129602215586489524340714121773618114220754086528011072622821376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2)))) = N3.frac (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299) (2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G000082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G000082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409476656339 : Int) * 1099511627776 - (818953312677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818953312677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818953312677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818953312677 : Int) = (1 : Int) * 1099511627776 * (818953312677 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) / q11EdgeS001G000082F04LogDown) = N3.frac (1) (818953312677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1322574447251782608594591476351703500777503367349190182203697901862501914701696862425105085554376942574539079142150409966658067554930736776 : Int) * 2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 - (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605) * (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) = (-793940285620533665518009522606261779782444812643162781924746216150378495118161712516831922764882983519619388291680273618526468038690566953344474993340577944566113 : Int) * 4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 * 2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) = N3.frac (-793940285620533665518009522606261779782444812643162781924746216150378495118161712516831922764882983519619388291680273618526468038690566953344474993340577944566113) (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-793940285620533665518009522606261779782444812643162781924746216150378495118161712516831922764882983519619388291680273618526468038690566953344474993340577944566113 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) * (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Int) = (993191850068307039850292602145194911994930580706097109888981342838928345759382205039911927397113123448083684523748218430653852205291249851097543857742802408634966014225488686703 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogK : Rat) * L2.lo)) = N3.frac (993191850068307039850292602145194911994930580706097109888981342838928345759382205039911927397113123448083684523748218430653852205291249851097543857742802408634966014225488686703) (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1322574447251782608594591476351703500777503367349190182203697901862501914701696862425105085554376942574539079142150409966658067554930736776 : Int) * 2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 + (66726889616367108289144915087728599690106922823695071698384783561391295044643353821215378352304953779460262852686912449536720708381286014074479316299 : Int) * 4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605) * (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) = (-793940285466394550504201502458337025929791747359015790202010600527109645091347820963705775437875459525794945061127066428819700280260742116983704300828530723915423 : Int) * 4489477254291639640701801790232852356780651851313760026037904722827619145612590263377908185844680605430981416482820767951075050663141837605 * 2333358679328126854044981791062144823076267669343357201957399784935108071062584394613136482366370564801107793244762170357060886809057110377043264005536311410688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) = N3.frac (-793940285466394550504201502458337025929791747359015790202010600527109645091347820963705775437875459525794945061127066428819700280260742116983704300828530723915423) (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818953312677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-793940285466394550504201502458337025929791747359015790202010600527109645091347820963705775437875459525794945061127066428819700280260742116983704300828530723915423 : Int) * 818953312677 + (1 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) * (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) = (-793940285463103728875048483936219662016861724430432208583330373720218993914232758542210387778431211266024305131801576053314211974054112182794522467420903124371103 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 * 818953312677 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) / q11EdgeS001G000082F04LogDown)) = N3.frac (-793940285463103728875048483936219662016861724430432208583330373720218993914232758542210387778431211266024305131801576053314211974054112182794522467420903124371103) (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-793940285463103728875048483936219662016861724430432208583330373720218993914232758542210387778431211266024305131801576053314211974054112182794522467420903124371103 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640) * (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Int) = (993191850083320728572820221918848518110664186284022909923059404646437669510211304169037697386023367637180528146211220213956534421155684723832031817748223150203333001411764801937 : Int) * 2695029274623986516421953968676777270653089158091577568260796751600049822077284975778172637133158002345279501197700306762405324264460962485484969926394439679344640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) / q11EdgeS001G000082F04LogDown)) + ((q11EdgeS001G000082F04LogK : Rat) * L2.hi)) = N3.frac (993191850083320728572820221918848518110664186284022909923059404646437669510211304169037697386023367637180528146211220213956534421155684723832031817748223150203333001411764801937) (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248830441011 : Int) * 257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 ≤ (993191850068307039850292602145194911994930580706097109888981342838928345759382205039911927397113123448083684523748218430653852205291249851097543857742802408634966014225488686703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182838194831824139064767397887305451967802321293846965749102802983851312737831349453087813938322102143561316044335917451331526526851025310833581966427814187505837825888016662528 rfl
  have hInt115 : (993191850068307039850292602145194911994930580706097109888981342838928345759382205039911927397113123448083684523748218430653852205291249851097543857742802408634966014225488686703 : Int) * 1099511627776 < ((4248830441011 : Int)+1) * 257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74179825285362075041025026188467526877134922939434891575573400896463497259468319410034423947454227120629310214294864367287755648638492138114798496828491476494162174111983337471 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogK : Rat) * L2.lo))) = N3.frac (4248830441011) 1099511627776 := root129_rdn_cert (4248830441011 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248830441076 : Int)-1) * 257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 < (993191850083320728572820221918848518110664186284022909923059404646437669510211304169037697386023367637180528146211220213956534421155684723832031817748223150203333001411764801937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241410233560423654742733396120440119262568299580054106395539092214784085963391914549336645964152711873380724586288821531648865162158165737570977663612464962829223414613107802111 rfl
  have hInt119 : (993191850083320728572820221918848518110664186284022909923059404646437669510211304169037697386023367637180528146211220213956534421155684723832031817748223150203333001411764801937 : Int) * 1099511627776 ≤ (4248830441076 : Int) * 257018020117186214105792424075772978844937244233281857324676203880314809997299668863122237885776329264190626258630781818619282175489517448948380463256305664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15607786556762559363059027955332859582368944653227750929137111665530724033907754313785591921623617390809901672341960286970417013331351711377402799643840701170776585386892197888 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) / q11EdgeS001G000082F04LogDown)) + ((q11EdgeS001G000082F04LogK : Rat) * L2.hi))) = N3.frac (4248830441076) 1099511627776 := root129_rup_cert (4248830441076 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082F04LogPositive.lo = N3.frac (4248830441011) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G000082F04LogPositive.hi = N3.frac (1062207610269) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248830441011 : Int) * 1099511627776 = (4248830441011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogK : Rat) * L2.lo))) = q11EdgeS001G000082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248830441076 : Int) * 274877906944 = (1062207610269 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082F04LogY * q11EdgeS001G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082F04LogY) * q11EdgeS001G000082F04LogP6) / ((1 : Rat) - (q11EdgeS001G000082F04LogY ^ 2))))) + ((q11EdgeS001G000082F04LogUp - q11EdgeS001G000082F04LogDown) / q11EdgeS001G000082F04LogDown)) + ((q11EdgeS001G000082F04LogK : Rat) * L2.hi))) = q11EdgeS001G000082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082F04LogValue : QI := ⟨((4248830441011 : Rat) / 1099511627776), ((1062207610269 : Rat) / 274877906944)⟩
theorem q11EdgeS001G000082F04LogValue_exact : logI q11EdgeS001G000082F04LogArgument = q11EdgeS001G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082F04LogArgument q11EdgeS001G000082F04LogK q11EdgeS001G000082F04LogPositive q11EdgeS001G000082F04LogValue q11EdgeS001G000082F04LogK_exact q11EdgeS001G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04LogArgument = N3.frac (74627272361629247371627220155933912589571481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (74627272361629247371627220155933912589571481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74627272361629247371627220155933912589571480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F04LogPositive.lo = N3.frac (4248830441011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082F04LogPositive.hi = N3.frac (1062207610269) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G000082F04LogValue.lo = N3.frac (4248830441011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082F04LogValue.hi = N3.frac (1062207610269) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248830441011 : Int) * 1099511627776 = (4248830441011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082F04LogPositive.lo = q11EdgeS001G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062207610269 : Int) * 274877906944 = (1062207610269 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G000082F04LogPositive.hi = q11EdgeS001G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082F04AtanMagnitude : Rat := ((8638249871036420223941 : Rat) / 88946765925000000000)
def q11EdgeS001G000082F04AtanReduced : Rat := ((88946765925000000000 : Rat) / 8638249871036420223941)
def q11EdgeS001G000082F04AtanRatio : Rat := ((88946765925000000000 : Rat) / 8638249871036420223941)
def q11EdgeS001G000082F04AtanDown : Rat := ((11321506653 : Rat) / 1099511627776)
def q11EdgeS001G000082F04AtanUp : Rat := ((5660753327 : Rat) / 549755813888)
def q11EdgeS001G000082F04AtanIndex : Nat := 0
theorem q11EdgeS001G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082F04AtanArgument = q11EdgeS001G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082F04AtanArgument = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (8638249871036420223941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638249871036420223941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082F04AtanMagnitude = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8638249871036420223941 : Int) * 88946765925000000000 = (8638249871036420223941 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082F04AtanArgument = q11EdgeS001G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082F04AtanMagnitude = q11EdgeS001G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G000082F04AtanMagnitude = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (8638249871036420223941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8549303105111420223940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (8638249871036420223941 : Int) = (88946765925000000000 : Int) * 1 * (8638249871036420223941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082F04AtanMagnitude) = N3.frac (88946765925000000000) (8638249871036420223941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082F04AtanReduced = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hInt14 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 8638249871036420223941 = (88946765925000000000 : Int) * 8638249871036420223941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082F04AtanMagnitude) = q11EdgeS001G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082F04AtanIndex_exact : atIdx q11EdgeS001G000082F04AtanReduced = q11EdgeS001G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G000082F04AtanReduced = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8638249871036420223941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8638249871036420223940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 8638249871036420223941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7926675743636420223940 rfl
  have hBridge13 : q11EdgeS001G000082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082F04AtanIndex]
theorem q11EdgeS001G000082F04AtanRatio_exact : (q11EdgeS001G000082F04AtanReduced - (q11EdgeS001G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082F04AtanReduced * ((q11EdgeS001G000082F04AtanIndex : Rat) / 4)) = q11EdgeS001G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G000082F04AtanReduced = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 8638249871036420223941) * (8638249871036420223941 : Int) = (88946765925000000000 : Int) * 8638249871036420223941 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082F04AtanReduced - ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (8638249871036420223941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8638249871036420223941 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082F04AtanReduced * ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082F04AtanReduced * ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (8638249871036420223941 : Int) = (88946765925000000000 : Int) * 8638249871036420223941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F04AtanReduced - ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F04AtanReduced * ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (8638249871036420223941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082F04AtanRatio = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hInt35 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8638249871036420223941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 8638249871036420223941 = (88946765925000000000 : Int) * 8638249871036420223941 := rfl
  have hBridge38 : ((q11EdgeS001G000082F04AtanReduced - ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F04AtanReduced * ((q11EdgeS001G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082F04AtanDown_exact : rdn q11EdgeS001G000082F04AtanRatio = q11EdgeS001G000082F04AtanDown := by
  have hBridge1 : q11EdgeS001G000082F04AtanRatio = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hInt2 : 0 < (8638249871036420223941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11321506653 : Int) * 8638249871036420223941 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2392376762148218620527 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((11321506653 : Int)+1) * 8638249871036420223941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6245873108888201603413 rfl
  have hBridge5 : (rdn q11EdgeS001G000082F04AtanRatio) = N3.frac (11321506653) 1099511627776 := root129_rdn_cert (11321506653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11321506653 : Int) * 1099511627776 = (11321506653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082F04AtanRatio) = q11EdgeS001G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082F04AtanUp_exact : rup q11EdgeS001G000082F04AtanRatio = q11EdgeS001G000082F04AtanUp := by
  have hBridge1 : q11EdgeS001G000082F04AtanRatio = N3.frac (88946765925000000000) (8638249871036420223941) := rfl
  have hInt2 : 0 < (8638249871036420223941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11321506654 : Int)-1) * 8638249871036420223941 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2392376762148218620526 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (11321506654 : Int) * 8638249871036420223941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6245873108888201603414 rfl
  have hBridge5 : (rup q11EdgeS001G000082F04AtanRatio) = N3.frac (11321506654) 1099511627776 := root129_rup_cert (11321506654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F04AtanUp = N3.frac (5660753327) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11321506654 : Int) * 549755813888 = (5660753327 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082F04AtanRatio) = q11EdgeS001G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082F04AtanH0 : Rat := ((994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G000082F04AtanH1 : Rat := ((822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G000082F04AtanH2 : Rat := ((136036921677411150305355908297090994729445739573634473737495853725315127957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G000082F04AtanH3 : Rat := ((16075192391868379791833733128118971124120819552951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G000082F04AtanH4 : Rat := ((13297030427144875612406255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F04AtanP1 : Rat := ((128176512893923262409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082F04AtanP2 : Rat := ((16429218457646076341591473891949872483281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082F04AtanP3 : Rat := ((2105839931473554358440055406362921370342315268418089828283929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082F04AtanP4 : Rat := ((269919219129058519561228773878077160299399105538521873738824348767236413624524961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082F04AtanP5 : Rat := ((34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082F04AtanP6 : Rat := ((4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082F04AtanH6_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 6 0 = q11EdgeS001G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082F04AtanH5_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 5 1 = q11EdgeS001G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-128176512893923262409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH6)) = q11EdgeS001G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 5 0 q11EdgeS001G000082F04AtanH6 q11EdgeS001G000082F04AtanH5 q11EdgeS001G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66850ad34217cd9b : q11EdgeS001G000082F04AtanH4 = N3.frac (13297030427144875612406255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanH4_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 4 2 = q11EdgeS001G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH4 = N3.frac (13297030427144875612406255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66850ad34217cd9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-128176512893923262409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-128176512893923262409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH5) = N3.frac (-128176512893923262409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-128176512893923262409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297030427144875612406255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH5)) = N3.frac (13297030427144875612406255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297030427144875612406255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297030427144875612406255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH5)) = q11EdgeS001G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 4 1 q11EdgeS001G000082F04AtanH5 q11EdgeS001G000082F04AtanH4 q11EdgeS001G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d52f385a1d2b20f8 : q11EdgeS001G000082F04AtanH3 = N3.frac (16075192391868379791833733128118971124120819552951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanH3_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 3 3 = q11EdgeS001G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH3 = N3.frac (16075192391868379791833733128118971124120819552951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52f385a1d2b20f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH4 = N3.frac (13297030427144875612406255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66850ad34217cd9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-128176512893923262409 : Int) * (13297030427144875612406255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-189374110221758343828575965734584584919774255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH4) = N3.frac (-189374110221758343828575965734584584919774255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-189374110221758343828575965734584584919774255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075192391868379791833733128118971124120819552951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH4)) = N3.frac (16075192391868379791833733128118971124120819552951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075192391868379791833733128118971124120819552951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075192391868379791833733128118971124120819552951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH4)) = q11EdgeS001G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 3 2 q11EdgeS001G000082F04AtanH4 q11EdgeS001G000082F04AtanH3 q11EdgeS001G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8fce573170db3de2 : q11EdgeS001G000082F04AtanH2 = N3.frac (136036921677411150305355908297090994729445739573634473737495853725315127957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanH2_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 2 4 = q11EdgeS001G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH2 = N3.frac (136036921677411150305355908297090994729445739573634473737495853725315127957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fce573170db3de2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH3 = N3.frac (16075192391868379791833733128118971124120819552951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d52f385a1d2b20f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-128176512893923262409 : Int) * (16075192391868379791833733128118971124120819552951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2060462104888614511599852022746197854104097157637207573564754843318959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH3) = N3.frac (-2060462104888614511599852022746197854104097157637207573564754843318959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2060462104888614511599852022746197854104097157637207573564754843318959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136036921677411150305355908297090994729445739573634473737495853725315127957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH3)) = N3.frac (136036921677411150305355908297090994729445739573634473737495853725315127957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136036921677411150305355908297090994729445739573634473737495853725315127957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136036921677411150305355908297090994729445739573634473737495853725315127957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH3)) = q11EdgeS001G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 2 3 q11EdgeS001G000082F04AtanH3 q11EdgeS001G000082F04AtanH2 q11EdgeS001G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ff043dd5ee0a0691 : q11EdgeS001G000082F04AtanH1 = N3.frac (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanH1_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 1 5 = q11EdgeS001G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH1 = N3.frac (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff043dd5ee0a0691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH2 = N3.frac (136036921677411150305355908297090994729445739573634473737495853725315127957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8fce573170db3de2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-128176512893923262409 : Int) * (136036921677411150305355908297090994729445739573634473737495853725315127957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-17436738245434319269997243406310193541829752204689993822636947589665224234606301318922723068413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH2) = N3.frac (-17436738245434319269997243406310193541829752204689993822636947589665224234606301318922723068413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-17436738245434319269997243406310193541829752204689993822636947589665224234606301318922723068413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH2)) = N3.frac (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH2)) = q11EdgeS001G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 1 4 q11EdgeS001G000082F04AtanH2 q11EdgeS001G000082F04AtanH1 q11EdgeS001G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e644a7a877da529e : q11EdgeS001G000082F04AtanH0 = N3.frac (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanH0_exact : hsum (-q11EdgeS001G000082F04AtanDown ^ 2) 0 6 = q11EdgeS001G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge8 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (-128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F04AtanH0 = N3.frac (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e644a7a877da529e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F04AtanH1 = N3.frac (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff043dd5ee0a0691
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-128176512893923262409 : Int) * (822302698614814078764273365145058633541415751850697246448143108168785598752842792854883635301376521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-35133297483903203725992372234913041175866867278337959976241411502730273406107046509758392530250361812382337193598166363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH1) = N3.frac (-35133297483903203725992372234913041175866867278337959976241411502730273406107046509758392530250361812382337193598166363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-35133297483903203725992372234913041175866867278337959976241411502730273406107046509758392530250361812382337193598166363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH1)) = N3.frac (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F04AtanDown ^ 2)) * q11EdgeS001G000082F04AtanH1)) = q11EdgeS001G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F04AtanDown ^ 2) 0 5 q11EdgeS001G000082F04AtanH1 q11EdgeS001G000082F04AtanH0 q11EdgeS001G000082F04AtanH1_exact hBridge33
theorem q11EdgeS001G000082F04AtanP0_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f250d413dbdf8d17 : q11EdgeS001G000082F04AtanP1 = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP1_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP1 = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f250d413dbdf8d17
  have hBridge2 : q11EdgeS001G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP0 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128176512893923262409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (128176512893923262409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP0 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 0 q11EdgeS001G000082F04AtanP0 q11EdgeS001G000082F04AtanP1 q11EdgeS001G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de48158da80e6518 : q11EdgeS001G000082F04AtanP2 = N3.frac (16429218457646076341591473891949872483281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP2_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP2 = N3.frac (16429218457646076341591473891949872483281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de48158da80e6518
  have hBridge2 : q11EdgeS001G000082F04AtanP1 = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f250d413dbdf8d17
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (128176512893923262409 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16429218457646076341591473891949872483281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP1 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (16429218457646076341591473891949872483281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16429218457646076341591473891949872483281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16429218457646076341591473891949872483281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP1 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 1 q11EdgeS001G000082F04AtanP1 q11EdgeS001G000082F04AtanP2 q11EdgeS001G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef2c3ae536c23f0a : q11EdgeS001G000082F04AtanP3 = N3.frac (2105839931473554358440055406362921370342315268418089828283929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP3_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP3 = N3.frac (2105839931473554358440055406362921370342315268418089828283929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef2c3ae536c23f0a
  have hBridge2 : q11EdgeS001G000082F04AtanP2 = N3.frac (16429218457646076341591473891949872483281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_de48158da80e6518
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16429218457646076341591473891949872483281 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2105839931473554358440055406362921370342315268418089828283929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP2 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (2105839931473554358440055406362921370342315268418089828283929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2105839931473554358440055406362921370342315268418089828283929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2105839931473554358440055406362921370342315268418089828283929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP2 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 2 q11EdgeS001G000082F04AtanP2 q11EdgeS001G000082F04AtanP3 q11EdgeS001G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fd0c82c48089cbf : q11EdgeS001G000082F04AtanP4 = N3.frac (269919219129058519561228773878077160299399105538521873738824348767236413624524961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP4_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP4 = N3.frac (269919219129058519561228773878077160299399105538521873738824348767236413624524961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fd0c82c48089cbf
  have hBridge2 : q11EdgeS001G000082F04AtanP3 = N3.frac (2105839931473554358440055406362921370342315268418089828283929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef2c3ae536c23f0a
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2105839931473554358440055406362921370342315268418089828283929 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (269919219129058519561228773878077160299399105538521873738824348767236413624524961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP3 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (269919219129058519561228773878077160299399105538521873738824348767236413624524961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269919219129058519561228773878077160299399105538521873738824348767236413624524961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (269919219129058519561228773878077160299399105538521873738824348767236413624524961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP3 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 3 q11EdgeS001G000082F04AtanP3 q11EdgeS001G000082F04AtanP4 q11EdgeS001G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_024e17a55ec9ae11 : q11EdgeS001G000082F04AtanP5 = N3.frac (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP5_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP5 = N3.frac (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_024e17a55ec9ae11
  have hBridge2 : q11EdgeS001G000082F04AtanP4 = N3.frac (269919219129058519561228773878077160299399105538521873738824348767236413624524961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4fd0c82c48089cbf
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269919219129058519561228773878077160299399105538521873738824348767236413624524961 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP4 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP4 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 4 q11EdgeS001G000082F04AtanP4 q11EdgeS001G000082F04AtanP5 q11EdgeS001G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1826bb1ca45ba1b0 : q11EdgeS001G000082F04AtanP6 = N3.frac (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanP6_exact : (q11EdgeS001G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G000082F04AtanP6 = N3.frac (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1826bb1ca45ba1b0
  have hBridge2 : q11EdgeS001G000082F04AtanP5 = N3.frac (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_024e17a55ec9ae11
  have hBridge3 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11321506653 : Int) * (11321506653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (128176512893923262409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F04AtanDown ^ 2) = (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanDown) := pow_two q11EdgeS001G000082F04AtanDown
  have hBridge10 : (q11EdgeS001G000082F04AtanDown ^ 2) = N3.frac (128176512893923262409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34597304271013467831979826088578012447935546982516919036878878201873307631993699396132321509973491049 : Int) * (128176512893923262409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F04AtanP5 * (q11EdgeS001G000082F04AtanDown ^ 2)) = N3.frac (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F04AtanP5 * (q11EdgeS001G000082F04AtanDown ^ 2)) = q11EdgeS001G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F04AtanDown ^ 2) 5 q11EdgeS001G000082F04AtanP5 q11EdgeS001G000082F04AtanP6 q11EdgeS001G000082F04AtanP5_exact hBridge19
def q11EdgeS001G000082F04AtanSeries : QI := ⟨((176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Rat) / (5005 * 2 ^ 520)), ((176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G000082F04AtanShifted : QI := ⟨((176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Rat) / (5005 * 2 ^ 520)), ((176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G000082F04AtanPositive : QI := ⟨((511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G000082F04AtanValue : QI := ⟨((428946929905 : Rat) / 274877906944), ((857893859811 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e23a991b67ff36eb : q11EdgeS001G000082F04AtanSeries.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1a745a6c2ec5f44 : q11EdgeS001G000082F04AtanSeries.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanSeries_exact : atser q11EdgeS001G000082F04AtanRatio = q11EdgeS001G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082F04AtanRatio q11EdgeS001G000082F04AtanDown q11EdgeS001G000082F04AtanUp q11EdgeS001G000082F04AtanH0 q11EdgeS001G000082F04AtanP6 q11EdgeS001G000082F04AtanSeries
    q11EdgeS001G000082F04AtanDown_exact q11EdgeS001G000082F04AtanUp_exact q11EdgeS001G000082F04AtanH0_exact q11EdgeS001G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04AtanDown = N3.frac (11321506653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082F04AtanUp = N3.frac (5660753327) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082F04AtanH0 = N3.frac (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e644a7a877da529e
  have hBridge7 : q11EdgeS001G000082F04AtanP6 = N3.frac (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1826bb1ca45ba1b0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11321506653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11321506653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11321506653 : Int) * (994131069765975903813802888848924658575760863371972714479827610856646604203077752885903702620322814741010338872314186783397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (11255061520309503348065657479333720033961230119202813100717837730606619558755002542374048719133318280098035023484689583174513805440241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) = N3.frac (11255061520309503348065657479333720033961230119202813100717837730606619558755002542374048719133318280098035023484689583174513805440241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11321506653 : Int) * (4434561816988544116228564819540515074043066712194700078704953925875037425374674848260233410734433375970429237629039677041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) = N3.frac (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat)) = N3.frac (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11255061520309503348065657479333720033961230119202813100717837730606619558755002542374048719133318280098035023484689583174513805440241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) - ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat))) = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11255061520309503348065657479333720033961230119202813100717837730606619558755002542374048719133318280098035023484689583174513805440241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (50205921114175570636665701873069685813825367390635133172397759495852705058003372312289998034962769082234464945082890649620652853773 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176884948152292128346501632458373412898421900247965245678987155923715400337424213651186577689543613469038462617948906087128006480126092240487134516350869872013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) + ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat))) = N3.frac (176884948152292128346501632458373412898421900247965245678987155923715400337424213651186577689543613469038462617948906087128006480126092240487134516350869872013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5660753327 : Int) * 1099511627776 - (11321506653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082F04AtanUp - q11EdgeS001G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((176884948152292128346501632458373412898421900247965245678987155923715400337424213651186577689543613469038462617948906087128006480126092240487134516350869872013 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) + ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F04AtanUp - q11EdgeS001G000082F04AtanDown)) = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082F04AtanSeries.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23a991b67ff36eb
  have hBridge52 : q11EdgeS001G000082F04AtanSeries.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1a745a6c2ec5f44
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) - ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat))) = q11EdgeS001G000082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanH0) + ((q11EdgeS001G000082F04AtanDown * q11EdgeS001G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F04AtanUp - q11EdgeS001G000082F04AtanDown)) = q11EdgeS001G000082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48ece5b68ef1b8c5 : q11EdgeS001G000082F04AtanShifted.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2b1a0cb4e3247d1 : q11EdgeS001G000082F04AtanShifted.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanShifted_exact : atanS q11EdgeS001G000082F04AtanReduced = q11EdgeS001G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082F04AtanReduced q11EdgeS001G000082F04AtanRatio q11EdgeS001G000082F04AtanIndex q11EdgeS001G000082F04AtanSeries q11EdgeS001G000082F04AtanShifted
    q11EdgeS001G000082F04AtanIndex_exact q11EdgeS001G000082F04AtanRatio_exact q11EdgeS001G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04AtanSeries.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e23a991b67ff36eb
  have hBridge5 : q11EdgeS001G000082F04AtanSeries.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1a745a6c2ec5f44
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082F04AtanSeries.lo) = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082F04AtanSeries.hi) = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082F04AtanShifted.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ece5b68ef1b8c5
  have hBridge17 : q11EdgeS001G000082F04AtanShifted.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2b1a0cb4e3247d1
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082F04AtanSeries.lo) = q11EdgeS001G000082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082F04AtanSeries.hi) = q11EdgeS001G000082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c8b93094c7dcabe : q11EdgeS001G000082F04AtanPositive.lo = N3.frac (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_414978d80b928176 : q11EdgeS001G000082F04AtanPositive.hi = N3.frac (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F04AtanPositive_exact : atanP q11EdgeS001G000082F04AtanMagnitude = q11EdgeS001G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082F04AtanMagnitude q11EdgeS001G000082F04AtanReduced q11EdgeS001G000082F04AtanShifted q11EdgeS001G000082F04AtanPositive
    q11EdgeS001G000082F04AtanReduced_exact q11EdgeS001G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04AtanMagnitude = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (8638249871036420223941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8549303105111420223940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082F04AtanShifted.lo = N3.frac (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48ece5b68ef1b8c5
  have hBridge24 : q11EdgeS001G000082F04AtanShifted.hi = N3.frac (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2b1a0cb4e3247d1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (176884948167916479840833173576438307033536697608236979383025336533765480920349199203979504618245745514871239933603839877390646627717809358761972384308852202893 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F04AtanShifted.hi) = N3.frac (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (176884948152292128346501593799814154983232510015374803415329079278182509548371670904911765882960718806441782154650419165795813159588084526661334308448172466803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F04AtanShifted.lo) = N3.frac (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082F04AtanPositive.lo = N3.frac (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c8b93094c7dcabe
  have hBridge46 : q11EdgeS001G000082F04AtanPositive.hi = N3.frac (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_414978d80b928176
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F04AtanShifted.hi) = q11EdgeS001G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F04AtanShifted.lo) = q11EdgeS001G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082F04AtanValue_exact : atanI q11EdgeS001G000082F04AtanArgument = q11EdgeS001G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082F04AtanArgument q11EdgeS001G000082F04AtanMagnitude q11EdgeS001G000082F04AtanPositive q11EdgeS001G000082F04AtanValue
    q11EdgeS001G000082F04AtanMagnitude_exact q11EdgeS001G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04AtanArgument = N3.frac (8638249871036420223941) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (8638249871036420223941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638249871036420223941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F04AtanPositive.lo = N3.frac (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c8b93094c7dcabe
  have hBridge10 : q11EdgeS001G000082F04AtanPositive.hi = N3.frac (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_414978d80b928176
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1715787719620 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 248403807343332031929371079508374950436288413812882260762846897078285874881846635048625199193787261608572909473447772691192494325013580057176693854673729528901416527748661248 rfl
  have hInt13 : (511323364658590299754388294129134147984039601526346641983859092671980906004122912953740014734457565064093473721764487169788125946573851124460717723854280613530373958864312423 : Int) * 1099511627776 < ((1715787719620 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79262592507071769258949209144067724700597454996028524664430568868137118138261287895190137048035744522230847607720990416830153055229547787461491757022808071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G000082F04AtanPositive.lo) = N3.frac (1715787719620) 1099511627776 := root129_rdn_cert (1715787719620 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1715787719622 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 248403809144697925993215559739267169964330661845459614464260246812259587409983543647478249544070688594244293116732624174383500262998215361832188137462358207319828135344603135 rfl
  have hInt17 : (511323364658888310610639578928691040495579351078908747326700814520442554569549276943229128500508823114260805136611477198755949996798453424499820792219513734292146735067326361 : Int) * 1099511627776 ≤ (1715787719622 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79262590705705875195104728913175505172555206963451170963017219134163405610124379296337086697752317536559463964436138933639147117244912482805997474234179392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G000082F04AtanPositive.hi) = N3.frac (1715787719622) 1099511627776 := root129_rup_cert (1715787719622 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082F04AtanValue.lo = N3.frac (428946929905) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G000082F04AtanValue.hi = N3.frac (857893859811) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715787719620 : Int) * 274877906944 = (428946929905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082F04AtanPositive.lo) = q11EdgeS001G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715787719622 : Int) * 549755813888 = (857893859811 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082F04AtanPositive.hi) = q11EdgeS001G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082F04 : EV := ⟨⟨((7197839889785 : Rat) / 1099511627776), ((3598919945005 : Rat) / 549755813888)⟩, ⟨((4248830441011 : Rat) / 2199023255552), ((1062207610269 : Rat) / 549755813888)⟩, ⟨((428946929905 : Rat) / 274877906944), ((857893859811 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082F04AtU_exact : edge q11EdgeS001G000082F04U q11EdgeS001G000082Y = q11EdgeS001G000082F04 := by
  refine q11Edge082_exact q11EdgeS001G000082F04U q11EdgeS001G000082Y q11EdgeS001G000082F04LogArgument q11EdgeS001G000082F04AtanArgument q11EdgeS001G000082F04LogValue q11EdgeS001G000082F04AtanValue q11EdgeS001G000082F04
    q11EdgeS001G000082F04LogArgument_exact q11EdgeS001G000082F04AtanArgument_exact q11EdgeS001G000082F04LogValue_exact q11EdgeS001G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F04U = N3.frac (8638249871036420223941) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (8638249871036420223941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8638249871036420223941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082F04LogValue.lo = N3.frac (4248830441011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082F04LogValue.hi = N3.frac (1062207610269) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248830441011 : Int) * (2199023255552 : Int) = (4248830441011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) = N3.frac (4248830441011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062207610269 : Int) * (549755813888 : Int) = (1062207610269 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) = N3.frac (1062207610269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082F04AtanValue.lo = N3.frac (428946929905) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G000082F04AtanValue.hi = N3.frac (857893859811) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248830441011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049807185459 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049807185459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8638249871036420223941 : Int) * (2049807185459 : Int) * (2751433119855590821005717667840000 : Int) = (17706746655440734262519287698873919 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (17706746655440734262519287698873919) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (428946929905 : Int) * (1074778562443590164455358464 : Int) = (119229506776585679647265625 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.lo) = N3.frac (119229506776585679647265625) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17706746655440734262519287698873919 : Int) * 1074778562443590164455358464 + (119229506776585679647265625 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (18011974192788793602416287698873919 : Int) * 2751433119855590821005717667840000 * 1074778562443590164455358464 := rfl
  have hBridge57 : ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.lo)) = N3.frac (18011974192788793602416287698873919) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062207610269 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512451796381 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (512451796381) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8638249871036420223941 : Int) * (512451796381 : Int) * (687858279963897705251429416960000 : Int) = (4426686664000555126034163753357521 : Int) * 1251206922395609045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (4426686664000555126034163753357521) (687858279963897705251429416960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (857893859811 : Int) * (2149557124887180328910716928 : Int) = (238459013553449317938046875 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.hi) = N3.frac (238459013553449317938046875) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687858279963897705251429416960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4426686664000555126034163753357521 : Int) * 2149557124887180328910716928 + (238459013553449317938046875 : Int) * 687858279963897705251429416960000) * (687858279963897705251429416960000 : Int) = (4502993548337658907774338753357521 : Int) * 687858279963897705251429416960000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.hi)) = N3.frac (4502993548337658907774338753357521) (687858279963897705251429416960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7197839889785 : Int) * 2751433119855590821005717667840000 ≤ (18011974192788793602416287698873919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345564580174933423695162867974144 rfl
  have hInt80 : (18011974192788793602416287698873919 : Int) * 1099511627776 < ((7197839889785 : Int)+1) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2405868539680657397310554799865855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.lo))) = N3.frac (7197839889785) 1099511627776 := root129_rdn_cert (7197839889785 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687858279963897705251429416960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7197839890010 : Int)-1) * 687858279963897705251429416960000 < (4502993548337658907774338753357521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444097310153247724773100849463295 rfl
  have hInt84 : (4502993548337658907774338753357521 : Int) * 1099511627776 ≤ (7197839890010 : Int) * 687858279963897705251429416960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243760969810649980478328567496704 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.hi))) = N3.frac (7197839890010) 1099511627776 := root129_rup_cert (7197839890010 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082F04.g.lo = N3.frac (7197839889785) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7197839889785 : Int) * 1099511627776 = (7197839889785 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.lo))) = q11EdgeS001G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082F04.g.hi = N3.frac (3598919945005) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7197839890010 : Int) * 549755813888 = (3598919945005 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F04AtanValue.hi))) = q11EdgeS001G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082F04.l.lo = N3.frac (4248830441011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248830441011 : Int) * 2199023255552 = (4248830441011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.lo) = q11EdgeS001G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082F04.l.hi = N3.frac (1062207610269) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062207610269 : Int) * 549755813888 = (1062207610269 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F04LogValue.hi) = q11EdgeS001G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082F04.a.lo = N3.frac (428946929905) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428946929905 : Int) * 274877906944 = (428946929905 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G000082F04AtanValue.lo = q11EdgeS001G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082F04.a.hi = N3.frac (857893859811) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857893859811 : Int) * 549755813888 = (857893859811 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082F04AtanValue.hi = q11EdgeS001G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082F04_exact : edge (q11EdgeS001G000082X + frequencyEdge 4) q11EdgeS001G000082Y = q11EdgeS001G000082F04 := by
  rw [q11EdgeS001G000082F04U_exact]
  exact q11EdgeS001G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
