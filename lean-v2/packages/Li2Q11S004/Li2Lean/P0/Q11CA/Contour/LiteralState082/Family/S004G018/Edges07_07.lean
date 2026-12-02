/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G018.Coordinates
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
def q11EdgeS004G018082P07U : Rat := ((172168384603165303163 : Rat) / 178246836101658325625)
def q11EdgeS004G018082P07LogArgument : Rat := ((47665953938223826395018245748713697804569 : Rat) / 31771934580251445801762360168878531640625)
def q11EdgeS004G018082P07AtanArgument : Rat := ((172168384603165303163 : Rat) / 134253496346875000000)
theorem q11EdgeS004G018082P07U_exact : q11EdgeS004G018082X - pinnedEdge 7 = q11EdgeS004G018082P07U := by
  have hBridge1 : q11EdgeS004G018082X = N3.frac (2981568601740247355929) (1425974688813266605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1425974688813266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((2981568601740247355929 : Int) * 32 - (36 : Int) * 1425974688813266605000) * (178246836101658325625 : Int) = (172168384603165303163 : Int) * 1425974688813266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G018082X - pinnedEdge 7) = N3.frac (172168384603165303163) (178246836101658325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G018082P07U = N3.frac (172168384603165303163) (178246836101658325625) := rfl
  have hInt9 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172168384603165303163 : Int) * 178246836101658325625 = (172168384603165303163 : Int) * 178246836101658325625 := rfl
  have hBridge12 : (q11EdgeS004G018082X - pinnedEdge 7) = q11EdgeS004G018082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G018082P07LogArgument_exact : q11EdgeS004G018082P07U ^ 2 + q11EdgeS004G018082Y ^ 2 = q11EdgeS004G018082P07LogArgument := by
  have hBridge1 : q11EdgeS004G018082P07U = N3.frac (172168384603165303163) (178246836101658325625) := rfl
  have hInt2 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172168384603165303163 : Int) * (172168384603165303163 : Int) * (31771934580251445801762360168878531640625 : Int) = (29641952656863447424695980123713697804569 : Int) * 178246836101658325625 * 178246836101658325625 := rfl
  have hBridge6 : (q11EdgeS004G018082P07U * q11EdgeS004G018082P07U) = N3.frac (29641952656863447424695980123713697804569) (31771934580251445801762360168878531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07U ^ 2) = (q11EdgeS004G018082P07U * q11EdgeS004G018082P07U) := pow_two q11EdgeS004G018082P07U
  have hBridge8 : (q11EdgeS004G018082P07U ^ 2) = N3.frac (29641952656863447424695980123713697804569) (31771934580251445801762360168878531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt10 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214805594155000000 : Int) * (214805594155000000 : Int) * (81336152525443701252511642032329041 : Int) = (46141443280282570164025000000000000 : Int) * 285194937762653321 * 285194937762653321 := rfl
  have hBridge14 : (q11EdgeS004G018082Y * q11EdgeS004G018082Y) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G018082Y ^ 2) = (q11EdgeS004G018082Y * q11EdgeS004G018082Y) := pow_two q11EdgeS004G018082Y
  have hBridge16 : (q11EdgeS004G018082Y ^ 2) = N3.frac (46141443280282570164025000000000000) (81336152525443701252511642032329041) := hBridge15.trans hBridge14
  have hInt17 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81336152525443701252511642032329041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((29641952656863447424695980123713697804569 : Int) * 81336152525443701252511642032329041 + (46141443280282570164025000000000000 : Int) * 31771934580251445801762360168878531640625) * (31771934580251445801762360168878531640625 : Int) = (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 * 81336152525443701252511642032329041 := rfl
  have hBridge21 : ((q11EdgeS004G018082P07U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G018082P07LogArgument = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := rfl
  have hInt23 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 = (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 := rfl
  have hBridge26 : ((q11EdgeS004G018082P07U ^ 2) + (q11EdgeS004G018082Y ^ 2)) = q11EdgeS004G018082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G018082P07AtanArgument_exact : q11EdgeS004G018082P07U / q11EdgeS004G018082Y = q11EdgeS004G018082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G018082P07U = N3.frac (172168384603165303163) (178246836101658325625) := rfl
  have hBridge2 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
  have hInt3 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214805594155000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (172168384603165303163 : Int) * 285194937762653321 * (134253496346875000000 : Int) = (172168384603165303163 : Int) * 178246836101658325625 * (214805594155000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G018082P07U / q11EdgeS004G018082Y) = N3.frac (172168384603165303163) (134253496346875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G018082P07AtanArgument = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hInt10 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (172168384603165303163 : Int) * 134253496346875000000 = (172168384603165303163 : Int) * 134253496346875000000 := rfl
  have hBridge13 : (q11EdgeS004G018082P07U / q11EdgeS004G018082Y) = q11EdgeS004G018082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G018082P07LogK : Int := 1
def q11EdgeS004G018082P07LogDown : Rat := ((412386523645 : Rat) / 549755813888)
def q11EdgeS004G018082P07LogUp : Rat := ((824773047291 : Rat) / 1099511627776)
def q11EdgeS004G018082P07LogY : Rat := ((-137369290243 : Rat) / 962142337533)
theorem q11EdgeS004G018082P07LogK_exact : logRed q11EdgeS004G018082P07LogArgument = q11EdgeS004G018082P07LogK := by
  have hBridge1 : q11EdgeS004G018082P07LogArgument = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := rfl
  have hInt2 : (31771934580251445801762360168878531640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2075358684534047197684574165529672138779 : Int) * 47665953938223826395018245748713697804569 + (-3113563991906903711621469379453372057410 : Int) * 31771934580251445801762360168878531640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G018082P07LogArgument.num = (47665953938223826395018245748713697804569 : Int) ∧ q11EdgeS004G018082P07LogArgument.den = (31771934580251445801762360168878531640625 : Nat) := N3.canonical hInt2 (2075358684534047197684574165529672138779) (-3113563991906903711621469379453372057410) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 47665953938223826395018245748713697804569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (47665953938223826395018245748713697804569 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 47665953938223826395018245748713697804569 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 31771934580251445801762360168878531640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31771934580251445801762360168878531640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31771934580251445801762360168878531640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63543869160502891603524720337757063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47665953938223826395018245748713697804569 : Int) * 1 * (63543869160502891603524720337757063281250 : Int) = (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G018082P07LogArgument / pow2z (1 : Int)) = N3.frac (47665953938223826395018245748713697804569) (63543869160502891603524720337757063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (63543869160502891603524720337757063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63543869160502891603524720337757063281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (47665953938223826395018245748713697804569 : Int) * 3 ≤ (4 : Int) * 63543869160502891603524720337757063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111177614827340087229044144104887159711293 rfl
  have hBridge42 : (q11EdgeS004G018082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (63543869160502891603524720337757063281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63543869160502891603524720337757063281249 rfl
  have hInt45 : (2 : Int) * 63543869160502891603524720337757063281250 ≤ (47665953938223826395018245748713697804569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15910123493665695978005296570626966851207 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G018082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G018082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G018082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 47665953938223826395018245748713697804569 : Int) - (Nat.log2 31771934580251445801762360168878531640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G018082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G018082P07LogDown_exact : rdn (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK) = q11EdgeS004G018082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogArgument = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := rfl
  have hInt10 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63543869160502891603524720337757063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47665953938223826395018245748713697804569 : Int) * 1 * (63543869160502891603524720337757063281250 : Int) = (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK) = N3.frac (47665953938223826395018245748713697804569) (63543869160502891603524720337757063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63543869160502891603524720337757063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824773047290 : Int) * 63543869160502891603524720337757063281250 ≤ (47665953938223826395018245748713697804569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7293089118107262571258605091889899796044 rfl
  have hInt18 : (47665953938223826395018245748713697804569 : Int) * 1099511627776 < ((824773047290 : Int)+1) * 63543869160502891603524720337757063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56250780042395629032266115245867163485205 rfl
  have hBridge19 : (rdn (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK)) = N3.frac (824773047290) 1099511627776 := root129_rdn_cert (824773047290 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P07LogDown = N3.frac (412386523645) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824773047290 : Int) * 549755813888 = (412386523645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK)) = q11EdgeS004G018082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P07LogUp_exact : rup (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK) = q11EdgeS004G018082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G018082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G018082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G018082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogArgument = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := rfl
  have hInt10 : (31771934580251445801762360168878531640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63543869160502891603524720337757063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47665953938223826395018245748713697804569 : Int) * 1 * (63543869160502891603524720337757063281250 : Int) = (47665953938223826395018245748713697804569 : Int) * 31771934580251445801762360168878531640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK) = N3.frac (47665953938223826395018245748713697804569) (63543869160502891603524720337757063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (63543869160502891603524720337757063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824773047291 : Int)-1) * 63543869160502891603524720337757063281250 < (47665953938223826395018245748713697804569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7293089118107262571258605091889899796043 rfl
  have hInt18 : (47665953938223826395018245748713697804569 : Int) * 1099511627776 ≤ (824773047291 : Int) * 63543869160502891603524720337757063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56250780042395629032266115245867163485206 rfl
  have hBridge19 : (rup (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK)) = N3.frac (824773047291) 1099511627776 := root129_rup_cert (824773047291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G018082P07LogUp = N3.frac (824773047291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824773047291 : Int) * 1099511627776 = (824773047291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G018082P07LogArgument / pow2z q11EdgeS004G018082P07LogK)) = q11EdgeS004G018082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G018082P07LogY_exact : logCoordinate q11EdgeS004G018082P07LogDown = q11EdgeS004G018082P07LogY := by
  have hBridge1 : q11EdgeS004G018082P07LogDown = N3.frac (412386523645) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412386523645 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137369290243 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G018082P07LogDown - (1 : Rat)) = N3.frac (-137369290243) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412386523645 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962142337533 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G018082P07LogDown + (1 : Rat)) = N3.frac (962142337533) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137369290243 : Int) * 549755813888 * (962142337533 : Int) = (-137369290243 : Int) * 549755813888 * (962142337533 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G018082P07LogDown - (1 : Rat)) / (q11EdgeS004G018082P07LogDown + (1 : Rat))) = N3.frac (-137369290243) (962142337533) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G018082P07LogDown = ((q11EdgeS004G018082P07LogDown - (1 : Rat)) / (q11EdgeS004G018082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G018082P07LogDown = N3.frac (-137369290243) (962142337533) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt23 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137369290243 : Int) * 962142337533 = (-137369290243 : Int) * 962142337533 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G018082P07LogDown = q11EdgeS004G018082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G018082P07LogH0 : Rat := ((1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396 : Rat) / 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555)
def q11EdgeS004G018082P07LogH1 : Rat := ((392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609 : Rat) / 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995)
def q11EdgeS004G018082P07LogH2 : Rat := ((255093126183179080405736123276629186175733224728826689090101842874477856 : Rat) / 1256870140823726737781456557285347013418632768389005811356240062483277955)
def q11EdgeS004G018082P07LogH3 : Rat := ((118252291755533390799629963686754208488066875191 : Rat) / 814634893288992526867841982045774144418679777357)
def q11EdgeS004G018082P07LogH4 : Rat := ((127811475944751956552820 : Rat) / 1131432961600902033976331)
def q11EdgeS004G018082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P07LogP1 : Rat := ((18870321901865574999049 : Rat) / 925717877673465300526089)
def q11EdgeS004G018082P07LogP2 : Rat := ((356089048680027611524774017823276676350904401 : Rat) / 856953589044264865925911695398801372700169635921)
def q11EdgeS004G018082P07LogP3 : Rat := ((6719514974321201957013237367157192225244282697530084258685864914649 : Rat) / 793297257714715837093231021871011231846046136931242628985886584892042969)
def q11EdgeS004G018082P07LogP4 : Rat := ((126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801 : Rat) / 734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241)
def q11EdgeS004G018082P07LogP5 : Rat := ((2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249 : Rat) / 679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449)
def q11EdgeS004G018082P07LogP6 : Rat := ((45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201 : Rat) / 629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961)
theorem q11EdgeS004G018082P07LogH6_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 6 0 = q11EdgeS004G018082P07LogH6 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G018082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G018082P07LogH5_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 5 1 = q11EdgeS004G018082P07LogH5 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 925717877673465300526089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH6)) = q11EdgeS004G018082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 5 0 q11EdgeS004G018082P07LogH6 q11EdgeS004G018082P07LogH5 q11EdgeS004G018082P07LogH6_exact hBridge32
theorem q11EdgeS004G018082P07LogH4_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 4 2 = q11EdgeS004G018082P07LogH4 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH4 = N3.frac (127811475944751956552820) (1131432961600902033976331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10182896654408118305786979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (1 : Int) * (10182896654408118305786979 : Int) = (18870321901865574999049 : Int) * 925717877673465300526089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH5) = N3.frac (18870321901865574999049) (10182896654408118305786979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10182896654408118305786979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1131432961600902033976331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10182896654408118305786979 + (18870321901865574999049 : Int) * 9) * (1131432961600902033976331 : Int) = (127811475944751956552820 : Int) * 9 * 10182896654408118305786979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH5)) = N3.frac (127811475944751956552820) (1131432961600902033976331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1131432961600902033976331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1131432961600902033976331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127811475944751956552820 : Int) * 1131432961600902033976331 = (127811475944751956552820 : Int) * 1131432961600902033976331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH5)) = q11EdgeS004G018082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 4 1 q11EdgeS004G018082P07LogH5 q11EdgeS004G018082P07LogH4 q11EdgeS004G018082P07LogH5_exact hBridge32
theorem q11EdgeS004G018082P07LogH3_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 3 3 = q11EdgeS004G018082P07LogH3 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH3 = N3.frac (118252291755533390799629963686754208488066875191) (814634893288992526867841982045774144418679777357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH4 = N3.frac (127811475944751956552820) (1131432961600902033976331) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1131432961600902033976331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116376413326998932409691711720824877774097111051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (127811475944751956552820 : Int) * (116376413326998932409691711720824877774097111051 : Int) = (267982632647779769991178852275618673424252020 : Int) * 925717877673465300526089 * 1131432961600902033976331 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH4) = N3.frac (267982632647779769991178852275618673424252020) (116376413326998932409691711720824877774097111051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116376413326998932409691711720824877774097111051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (814634893288992526867841982045774144418679777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116376413326998932409691711720824877774097111051 + (267982632647779769991178852275618673424252020 : Int) * 7) * (814634893288992526867841982045774144418679777357 : Int) = (118252291755533390799629963686754208488066875191 : Int) * 7 * 116376413326998932409691711720824877774097111051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH4)) = N3.frac (118252291755533390799629963686754208488066875191) (814634893288992526867841982045774144418679777357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (814634893288992526867841982045774144418679777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (814634893288992526867841982045774144418679777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118252291755533390799629963686754208488066875191 : Int) * 814634893288992526867841982045774144418679777357 = (118252291755533390799629963686754208488066875191 : Int) * 814634893288992526867841982045774144418679777357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH4)) = q11EdgeS004G018082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 3 2 q11EdgeS004G018082P07LogH4 q11EdgeS004G018082P07LogH3 q11EdgeS004G018082P07LogH4_exact hBridge32
theorem q11EdgeS004G018082P07LogH2_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 2 4 = q11EdgeS004G018082P07LogH2 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH2 = N3.frac (255093126183179080405736123276629186175733224728826689090101842874477856) (1256870140823726737781456557285347013418632768389005811356240062483277955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH3 = N3.frac (118252291755533390799629963686754208488066875191) (814634893288992526867841982045774144418679777357) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (814634893288992526867841982045774144418679777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251374028164745347556291311457069402683726553677801162271248012496655591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (118252291755533390799629963686754208488066875191 : Int) * (251374028164745347556291311457069402683726553677801162271248012496655591 : Int) = (743819603686746569888962363911956698401334210205105363770766075564453 : Int) * 925717877673465300526089 * 814634893288992526867841982045774144418679777357 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH3) = N3.frac (743819603686746569888962363911956698401334210205105363770766075564453) (251374028164745347556291311457069402683726553677801162271248012496655591) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251374028164745347556291311457069402683726553677801162271248012496655591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1256870140823726737781456557285347013418632768389005811356240062483277955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251374028164745347556291311457069402683726553677801162271248012496655591 + (743819603686746569888962363911956698401334210205105363770766075564453 : Int) * 5) * (1256870140823726737781456557285347013418632768389005811356240062483277955 : Int) = (255093126183179080405736123276629186175733224728826689090101842874477856 : Int) * 5 * 251374028164745347556291311457069402683726553677801162271248012496655591 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH3)) = N3.frac (255093126183179080405736123276629186175733224728826689090101842874477856) (1256870140823726737781456557285347013418632768389005811356240062483277955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1256870140823726737781456557285347013418632768389005811356240062483277955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1256870140823726737781456557285347013418632768389005811356240062483277955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255093126183179080405736123276629186175733224728826689090101842874477856 : Int) * 1256870140823726737781456557285347013418632768389005811356240062483277955 = (255093126183179080405736123276629186175733224728826689090101842874477856 : Int) * 1256870140823726737781456557285347013418632768389005811356240062483277955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH3)) = q11EdgeS004G018082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 2 3 q11EdgeS004G018082P07LogH3 q11EdgeS004G018082P07LogH2 q11EdgeS004G018082P07LogH3_exact hBridge32
theorem q11EdgeS004G018082P07LogH1_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 1 5 = q11EdgeS004G018082P07LogH1 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH1 = N3.frac (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609) (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH2 = N3.frac (255093126183179080405736123276629186175733224728826689090101842874477856) (1256870140823726737781456557285347013418632768389005811356240062483277955) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1256870140823726737781456557285347013418632768389005811356240062483277955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (255093126183179080405736123276629186175733224728826689090101842874477856 : Int) * (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) = (4813689406029802971238814002615803352787058359921718987111798432606771001337713573633571558944 : Int) * 925717877673465300526089 * 1256870140823726737781456557285347013418632768389005811356240062483277955 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH2) = N3.frac (4813689406029802971238814002615803352787058359921718987111798432606771001337713573633571558944) (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 + (4813689406029802971238814002615803352787058359921718987111798432606771001337713573633571558944 : Int) * 3) * (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) = (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609 : Int) * 3 * 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH2)) = N3.frac (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609) (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609 : Int) * 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 = (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609 : Int) * 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH2)) = q11EdgeS004G018082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 1 4 q11EdgeS004G018082P07LogH2 q11EdgeS004G018082P07LogH1 q11EdgeS004G018082P07LogH2_exact hBridge32
theorem q11EdgeS004G018082P07LogH0_exact : hsum (q11EdgeS004G018082P07LogY ^ 2) 0 6 = q11EdgeS004G018082P07LogH0 := by
  have hBridge1 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt2 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge6 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge8 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G018082P07LogH0 = N3.frac (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396) (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G018082P07LogH1 = N3.frac (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609) (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995) := rfl
  have hInt19 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18870321901865574999049 : Int) * (392649409164193060984340342093197093690133508145747598228674615525988342783475728966709143581609 : Int) * (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) = (7409420745505649935648912996085462090781686655416869678086645914652991523916155149662023742138263742227019814628889841 : Int) * 925717877673465300526089 * 1163507159274489774039304584271743871012039349357477637724688451280144715346414046179226716067995 := rfl
  have hBridge23 : ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH1) = N3.frac (7409420745505649935648912996085462090781686655416869678086645914652991523916155149662023742138263742227019814628889841) (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 + (7409420745505649935648912996085462090781686655416869678086645914652991523916155149662023742138263742227019814628889841 : Int) * 1) * (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) = (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396 : Int) * 1 * 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH1)) = N3.frac (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396) (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396 : Int) * 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 = (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396 : Int) * 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G018082P07LogY ^ 2) * q11EdgeS004G018082P07LogH1)) = q11EdgeS004G018082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 0 5 q11EdgeS004G018082P07LogH1 q11EdgeS004G018082P07LogH0 q11EdgeS004G018082P07LogH1_exact hBridge32
theorem q11EdgeS004G018082P07LogP0_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P07LogP0 := by
  have hBridge1 : q11EdgeS004G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G018082P07LogP1_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P07LogP1 := by
  have hBridge1 : q11EdgeS004G018082P07LogP1 = N3.frac (18870321901865574999049) (925717877673465300526089) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18870321901865574999049 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 1 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP0 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18870321901865574999049 : Int) * 925717877673465300526089 = (18870321901865574999049 : Int) * 925717877673465300526089 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP0 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 0 q11EdgeS004G018082P07LogP0 q11EdgeS004G018082P07LogP1 q11EdgeS004G018082P07LogP0_exact hBridge19
theorem q11EdgeS004G018082P07LogP2_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P07LogP2 := by
  have hBridge1 : q11EdgeS004G018082P07LogP2 = N3.frac (356089048680027611524774017823276676350904401) (856953589044264865925911695398801372700169635921) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP1 = N3.frac (18870321901865574999049) (925717877673465300526089) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856953589044264865925911695398801372700169635921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18870321901865574999049 : Int) * (18870321901865574999049 : Int) * (856953589044264865925911695398801372700169635921 : Int) = (356089048680027611524774017823276676350904401 : Int) * 925717877673465300526089 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP1 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (356089048680027611524774017823276676350904401) (856953589044264865925911695398801372700169635921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856953589044264865925911695398801372700169635921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856953589044264865925911695398801372700169635921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (356089048680027611524774017823276676350904401 : Int) * 856953589044264865925911695398801372700169635921 = (356089048680027611524774017823276676350904401 : Int) * 856953589044264865925911695398801372700169635921 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP1 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 1 q11EdgeS004G018082P07LogP1 q11EdgeS004G018082P07LogP2 q11EdgeS004G018082P07LogP1_exact hBridge19
theorem q11EdgeS004G018082P07LogP3_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P07LogP3 := by
  have hBridge1 : q11EdgeS004G018082P07LogP3 = N3.frac (6719514974321201957013237367157192225244282697530084258685864914649) (793297257714715837093231021871011231846046136931242628985886584892042969) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP2 = N3.frac (356089048680027611524774017823276676350904401) (856953589044264865925911695398801372700169635921) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (856953589044264865925911695398801372700169635921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (793297257714715837093231021871011231846046136931242628985886584892042969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (356089048680027611524774017823276676350904401 : Int) * (18870321901865574999049 : Int) * (793297257714715837093231021871011231846046136931242628985886584892042969 : Int) = (6719514974321201957013237367157192225244282697530084258685864914649 : Int) * 856953589044264865925911695398801372700169635921 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP2 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (6719514974321201957013237367157192225244282697530084258685864914649) (793297257714715837093231021871011231846046136931242628985886584892042969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (793297257714715837093231021871011231846046136931242628985886584892042969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (793297257714715837093231021871011231846046136931242628985886584892042969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6719514974321201957013237367157192225244282697530084258685864914649 : Int) * 793297257714715837093231021871011231846046136931242628985886584892042969 = (6719514974321201957013237367157192225244282697530084258685864914649 : Int) * 793297257714715837093231021871011231846046136931242628985886584892042969 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP2 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 2 q11EdgeS004G018082P07LogP2 q11EdgeS004G018082P07LogP3 q11EdgeS004G018082P07LogP2_exact hBridge19
theorem q11EdgeS004G018082P07LogP4_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P07LogP4 := by
  have hBridge1 : q11EdgeS004G018082P07LogP4 = N3.frac (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801) (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP3 = N3.frac (6719514974321201957013237367157192225244282697530084258685864914649) (793297257714715837093231021871011231846046136931242628985886584892042969) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (793297257714715837093231021871011231846046136931242628985886584892042969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6719514974321201957013237367157192225244282697530084258685864914649 : Int) * (18870321901865574999049 : Int) * (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 : Int) = (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801 : Int) * 793297257714715837093231021871011231846046136931242628985886584892042969 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP3 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801) (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801 : Int) * 734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 = (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801 : Int) * 734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP3 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 3 q11EdgeS004G018082P07LogP3 q11EdgeS004G018082P07LogP4 q11EdgeS004G018082P07LogP3_exact hBridge19
theorem q11EdgeS004G018082P07LogP5_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P07LogP5 := by
  have hBridge1 : q11EdgeS004G018082P07LogP5 = N3.frac (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249) (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP4 = N3.frac (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801) (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126799410589847074065578769279740212430651610786436637782762516014889427821236050641168801 : Int) * (18870321901865574999049 : Int) * (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 : Int) = (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249 : Int) * 734369453775846792445587049293594183521884576347706664849608554963831599556308086289745693518241 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP4 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249) (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249 : Int) * 679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 = (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249 : Int) * 679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP4 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 4 q11EdgeS004G018082P07LogP4 q11EdgeS004G018082P07LogP5 q11EdgeS004G018082P07LogP4_exact hBridge19
theorem q11EdgeS004G018082P07LogP6_exact : (q11EdgeS004G018082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P07LogP6 := by
  have hBridge1 : q11EdgeS004G018082P07LogP6 = N3.frac (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201) (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961) := rfl
  have hBridge2 : q11EdgeS004G018082P07LogP5 = N3.frac (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249) (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449) := rfl
  have hBridge3 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hInt4 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge8 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge10 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge9.trans hBridge8
  have hInt11 : (679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2392745694797236969681180801843476502003463259513851445685787797128544634176610123060999266423944901765823470249 : Int) * (18870321901865574999049 : Int) * (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 : Int) = (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201 : Int) * 679818932177598871464318965686646836288959013115282150793556064023285732082128716015112284878126754511413252694617889449 * 925717877673465300526089 := rfl
  have hBridge15 : (q11EdgeS004G018082P07LogP5 * (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201) (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201 : Int) * 629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 = (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201 : Int) * 629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 := rfl
  have hBridge19 : (q11EdgeS004G018082P07LogP5 * (q11EdgeS004G018082P07LogY ^ 2)) = q11EdgeS004G018082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07LogY ^ 2) 5 q11EdgeS004G018082P07LogP5 q11EdgeS004G018082P07LogP6 q11EdgeS004G018082P07LogP5_exact hBridge19
def q11EdgeS004G018082P07LogPositive : QI := ⟨((6968739905 : Rat) / 17179869184), ((27874959623 : Rat) / 68719476736)⟩
theorem q11EdgeS004G018082P07LogPositive_exact : logPos q11EdgeS004G018082P07LogArgument q11EdgeS004G018082P07LogK = q11EdgeS004G018082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G018082P07LogArgument q11EdgeS004G018082P07LogK q11EdgeS004G018082P07LogDown q11EdgeS004G018082P07LogUp q11EdgeS004G018082P07LogY q11EdgeS004G018082P07LogH0 q11EdgeS004G018082P07LogP6 q11EdgeS004G018082P07LogPositive
    q11EdgeS004G018082P07LogDown_exact q11EdgeS004G018082P07LogUp_exact q11EdgeS004G018082P07LogY_exact q11EdgeS004G018082P07LogH0_exact q11EdgeS004G018082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07LogDown = N3.frac (412386523645) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082P07LogUp = N3.frac (824773047291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P07LogY = N3.frac (-137369290243) (962142337533) := rfl
  have hBridge7 : q11EdgeS004G018082P07LogH0 = N3.frac (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396) (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555) := rfl
  have hBridge8 : q11EdgeS004G018082P07LogP6 = N3.frac (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201) (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412386523645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412386523644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G018082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962142337533 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962142337532 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137369290243 : Int) * 1 < (0 : Int) * 962142337533 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137369290242 rfl
  have hBridge16 : q11EdgeS004G018082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G018082P07LogY) = N3.frac (137369290243) (962142337533) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137369290243) (962142337533))
  have hInt18 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137369290243 : Int) * (1084488798886968882502574023240361313824317571632304227931251603317801167868029552951383133528470776033972296717624311396 : Int) * (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) = (-148975456579586483771005455193097420670921488808962942761564128946422130397427717179880086937967326736954188856024650245590136509228 : Int) * 962142337533 * 1077079378141463232566925110244275851733535884976887358253164957403148176344113397801721109786332512291745276902995421555 := rfl
  have hBridge22 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0) = N3.frac (-148975456579586483771005455193097420670921488808962942761564128946422130397427717179880086937967326736954188856024650245590136509228) (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-148975456579586483771005455193097420670921488808962942761564128946422130397427717179880086937967326736954188856024650245590136509228 : Int) * (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) = (-297950913159172967542010910386194841341842977617925885523128257892844260794855434359760173875934653473908377712049300491180273018456 : Int) * 1 * 1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) = N3.frac (-297950913159172967542010910386194841341842977617925885523128257892844260794855434359760173875934653473908377712049300491180273018456) (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (605495934544977516229974065741218334386540155987549621357323380265544540428069776201856589594127495512099830739031013197877929057002071192514184952408391213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137369290243 : Int) * (45151881490126863395760276306847311524123687354521579105833441837895123770211274933794452976311269643612808009916307672030480054793201 : Int) * (605495934544977516229974065741218334386540155987549621357323380265544540428069776201856589594127495512099830739031013197877929057002071192514184952408391213 : Int) = (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 962142337533 * 629320539097688275711856773627038380749821114095611164800414171387745290620551433338602452149086116472013153558430307751060511772996450542334961 := rfl
  have hBridge32 : ((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) = N3.frac (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843) (605495934544977516229974065741218334386540155987549621357323380265544540428069776201856589594127495512099830739031013197877929057002071192514184952408391213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962142337533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137369290243 : Int) * (-137369290243 : Int) * (925717877673465300526089 : Int) = (18870321901865574999049 : Int) * 962142337533 * 962142337533 := rfl
  have hBridge37 : (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) = N3.frac (18870321901865574999049) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G018082P07LogY ^ 2) = (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogY) := pow_two q11EdgeS004G018082P07LogY
  have hBridge39 : (q11EdgeS004G018082P07LogY ^ 2) = N3.frac (18870321901865574999049) (925717877673465300526089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 925717877673465300526089 - (18870321901865574999049 : Int) * 1) * (925717877673465300526089 : Int) = (906847555771599725527040 : Int) * 1 * 925717877673465300526089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2)) = N3.frac (906847555771599725527040) (925717877673465300526089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (605495934544977516229974065741218334386540155987549621357323380265544540428069776201856589594127495512099830739031013197877929057002071192514184952408391213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (925717877673465300526089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (593153185775935173507695744185202506502536816610877888644570328374035526475276582662835826930447875970038702487789093209222947250572431730506037435490631680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (906847555771599725527040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 925717877673465300526089 * (593153185775935173507695744185202506502536816610877888644570328374035526475276582662835826930447875970038702487789093209222947250572431730506037435490631680 : Int) = (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 605495934544977516229974065741218334386540155987549621357323380265544540428069776201856589594127495512099830739031013197877929057002071192514184952408391213 * (906847555771599725527040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))) = N3.frac (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843) (593153185775935173507695744185202506502536816610877888644570328374035526475276582662835826930447875970038702487789093209222947250572431730506037435490631680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (593153185775935173507695744185202506502536816610877888644570328374035526475276582662835826930447875970038702487789093209222947250572431730506037435490631680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * (296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 : Int) = (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 1 * 593153185775935173507695744185202506502536816610877888644570328374035526475276582662835826930447875970038702487789093209222947250572431730506037435490631680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2)))) = N3.frac (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843) (296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G018082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G018082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G018082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G018082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((824773047291 : Int) * 549755813888 - (412386523645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824773047290 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412386523645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (824773047290 : Int) = (1 : Int) * 1099511627776 * (412386523645 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) / q11EdgeS004G018082P07LogDown) = N3.frac (1) (824773047290) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-297950913159172967542010910386194841341842977617925885523128257892844260794855434359760173875934653473908377712049300491180273018456 : Int) * 296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 - (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815) * (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) = (-6565764193798576941651170416373872856799330563696995032274094783785020140306269464590266733470033776822998117870102511838751836592129420955530713381230234743 : Int) * 1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 * 296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) = N3.frac (-6565764193798576941651170416373872856799330563696995032274094783785020140306269464590266733470033776822998117870102511838751836592129420955530713381230234743) (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G018082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6565764193798576941651170416373872856799330563696995032274094783785020140306269464590266733470033776822998117870102511838751836592129420955530713381230234743 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) * (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Int) = (883409543332087663354307108049746184468927387214031958102940177333842843570201155644041873620483369283418296272753910378644942853058908324658071880040470002432098324833081 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogK : Rat) * L2.lo)) = N3.frac (883409543332087663354307108049746184468927387214031958102940177333842843570201155644041873620483369283418296272753910378644942853058908324658071880040470002432098324833081) (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-297950913159172967542010910386194841341842977617925885523128257892844260794855434359760173875934653473908377712049300491180273018456 : Int) * 296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 + (6202481913434776436703405971645184465041585504434663638595918486245474613384561063811480820206318003185282994626428490738042667789509771512037843 : Int) * 1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815) * (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) = (-6565764192843394726982214845121548337165972156080590864591156583441248693424466374129044329643065730511225145379568930666281849018470850115946208568376406921 : Int) * 1036303670593617459730915737432581292619768746619000220548137331711307359840891358745371052220372885551576255579660369784524433723815 * 296576592887967586753847872092601253251268408305438944322285164187017763237638291331417913465223937985019351243894546604611473625286215865253018717745315840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) = N3.frac (-6565764192843394726982214845121548337165972156080590864591156583441248693424466374129044329643065730511225145379568930666281849018470850115946208568376406921) (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824773047290 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6565764192843394726982214845121548337165972156080590864591156583441248693424466374129044329643065730511225145379568930666281849018470850115946208568376406921 : Int) * 824773047290 + (1 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) * (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) = (-6565764192815706628144106286614065000135973249288419727517385101476923266246987338629198239088697974752039195581329992089169752990928650836051698593615950729 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 * 824773047290 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) / q11EdgeS004G018082P07LogDown)) = N3.frac (-6565764192815706628144106286614065000135973249288419727517385101476923266246987338629198239088697974752039195581329992089169752990928650836051698593615950729) (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G018082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6565764192815706628144106286614065000135973249288419727517385101476923266246987338629198239088697974752039195581329992089169752990928650836051698593615950729 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680) * (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Int) = (883409543425821480791469557639683524332075466185866675019697508204243813339879088726953256500754703979566033930834465624466759645259058834304878430711219918091476609408199 : Int) * 22836397652373504180046286151130296500347667439518798712815957642400367769298148432519179336822243224846490045779880088555083469147038621624482441266389319680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) / q11EdgeS004G018082P07LogDown)) + ((q11EdgeS004G018082P07LogK : Rat) * L2.hi)) = N3.frac (883409543425821480791469557639683524332075466185866675019697508204243813339879088726953256500754703979566033930834465624466759645259058834304878430711219918091476609408199) (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (445999353920 : Int) * 2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 ≤ (883409543332087663354307108049746184468927387214031958102940177333842843570201155644041873620483369283418296272753910378644942853058908324658071880040470002432098324833081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 571564056592464689364997121964703374536853574255620363448812794497238876250257839836407021071761653977335366017682404015806447748054903447098819367655108048503693803257856 rfl
  have hInt115 : (883409543332087663354307108049746184468927387214031958102940177333842843570201155644041873620483369283418296272753910378644942853058908324658071880040470002432098324833081 : Int) * 1099511627776 < ((445999353920 : Int)+1) * 2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606284535438394702805554764701622814537440271828859799440282287061023736025642851436250310091858648685179324932699837095480046425666278577330734738712891951496306196742143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogK : Rat) * L2.lo))) = N3.frac (445999353920) 1099511627776 := root129_rdn_cert (445999353920 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((445999353968 : Int)-1) * 2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 < (883409543425821480791469557639683524332075466185866675019697508204243813339879088726953256500754703979566033930834465624466759645259058834304878430711219918091476609408199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274102419134970800524606711420649874094428862657069464556929130526448110542021909867826984695112817855110309417158675830979448837115609667085840765616838081838238530535423 rfl
  have hInt119 : (883409543425821480791469557639683524332075466185866675019697508204243813339879088726953256500754703979566033930834465624466759645259058834304878430711219918091476609408199 : Int) * 1099511627776 ≤ (445999353968 : Int) * 2177848592030859392170551886666326189074293846084480162889095081558262612275900691272657331163620302662514690950382241111286494173721182024429554106368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 903746172895888591645945175245676314979864983427410698332165951031814501733878781404830346468507484807404381533223565280307045336605572357343713340751161918161761469464576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) / q11EdgeS004G018082P07LogDown)) + ((q11EdgeS004G018082P07LogK : Rat) * L2.hi))) = N3.frac (445999353968) 1099511627776 := root129_rup_cert (445999353968 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G018082P07LogPositive.lo = N3.frac (6968739905) (17179869184) := rfl
  have hBridge122 : q11EdgeS004G018082P07LogPositive.hi = N3.frac (27874959623) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (445999353920 : Int) * 17179869184 = (6968739905 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogK : Rat) * L2.lo))) = q11EdgeS004G018082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (445999353968 : Int) * 68719476736 = (27874959623 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G018082P07LogY * q11EdgeS004G018082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G018082P07LogY) * q11EdgeS004G018082P07LogP6) / ((1 : Rat) - (q11EdgeS004G018082P07LogY ^ 2))))) + ((q11EdgeS004G018082P07LogUp - q11EdgeS004G018082P07LogDown) / q11EdgeS004G018082P07LogDown)) + ((q11EdgeS004G018082P07LogK : Rat) * L2.hi))) = q11EdgeS004G018082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G018082P07LogValue : QI := ⟨((6968739905 : Rat) / 17179869184), ((27874959623 : Rat) / 68719476736)⟩
theorem q11EdgeS004G018082P07LogValue_exact : logI q11EdgeS004G018082P07LogArgument = q11EdgeS004G018082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G018082P07LogArgument q11EdgeS004G018082P07LogK q11EdgeS004G018082P07LogPositive q11EdgeS004G018082P07LogValue q11EdgeS004G018082P07LogK_exact q11EdgeS004G018082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07LogArgument = N3.frac (47665953938223826395018245748713697804569) (31771934580251445801762360168878531640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31771934580251445801762360168878531640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31771934580251445801762360168878531640624 rfl
  have hInt7 : (0 : Int) * 31771934580251445801762360168878531640625 < (47665953938223826395018245748713697804569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47665953938223826395018245748713697804568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G018082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P07LogPositive.lo = N3.frac (6968739905) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G018082P07LogPositive.hi = N3.frac (27874959623) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G018082P07LogValue.lo = N3.frac (6968739905) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G018082P07LogValue.hi = N3.frac (27874959623) (68719476736) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6968739905 : Int) * 17179869184 = (6968739905 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G018082P07LogPositive.lo = q11EdgeS004G018082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27874959623 : Int) * 68719476736 = (27874959623 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G018082P07LogPositive.hi = q11EdgeS004G018082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G018082P07AtanMagnitude : Rat := ((172168384603165303163 : Rat) / 134253496346875000000)
def q11EdgeS004G018082P07AtanReduced : Rat := ((134253496346875000000 : Rat) / 172168384603165303163)
def q11EdgeS004G018082P07AtanRatio : Rat := ((20508831578004090511 : Rat) / 1091434027453286212652)
def q11EdgeS004G018082P07AtanDown : Rat := ((10330307753 : Rat) / 549755813888)
def q11EdgeS004G018082P07AtanUp : Rat := ((20660615507 : Rat) / 1099511627776)
def q11EdgeS004G018082P07AtanIndex : Nat := 3
theorem q11EdgeS004G018082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G018082P07AtanArgument = q11EdgeS004G018082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G018082P07AtanArgument = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (134253496346875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134253496346874999999 rfl
  have hInt5 : (0 : Int) * 134253496346875000000 ≤ (172168384603165303163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172168384603165303163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G018082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G018082P07AtanMagnitude = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hInt8 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (172168384603165303163 : Int) * 134253496346875000000 = (172168384603165303163 : Int) * 134253496346875000000 := rfl
  have hBridge11 : q11EdgeS004G018082P07AtanArgument = q11EdgeS004G018082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G018082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G018082P07AtanMagnitude = q11EdgeS004G018082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G018082P07AtanMagnitude = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (134253496346875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134253496346874999999 rfl
  have hInt5 : (1 : Int) * 134253496346875000000 < (172168384603165303163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37914888256290303162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (134253496346875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 134253496346875000000 * (172168384603165303163 : Int) = (134253496346875000000 : Int) * 1 * (172168384603165303163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G018082P07AtanMagnitude) = N3.frac (134253496346875000000) (172168384603165303163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G018082P07AtanReduced = N3.frac (134253496346875000000) (172168384603165303163) := rfl
  have hInt14 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (134253496346875000000 : Int) * 172168384603165303163 = (134253496346875000000 : Int) * 172168384603165303163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G018082P07AtanMagnitude) = q11EdgeS004G018082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G018082P07AtanIndex_exact : atIdx q11EdgeS004G018082P07AtanReduced = q11EdgeS004G018082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G018082P07AtanReduced = N3.frac (134253496346875000000) (172168384603165303163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (172168384603165303163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172168384603165303162 rfl
  have hInt12 : (1 : Int) * 172168384603165303163 ≤ (134253496346875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901859586171834696837 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (172168384603165303163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172168384603165303162 rfl
  have hInt24 : (3 : Int) * 172168384603165303163 ≤ (134253496346875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 557522816965504090511 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (172168384603165303163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172168384603165303162 rfl
  have hInt36 : (5 : Int) * 172168384603165303163 ≤ (134253496346875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213186047759173484185 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G018082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G018082P07AtanIndex]
theorem q11EdgeS004G018082P07AtanRatio_exact : (q11EdgeS004G018082P07AtanReduced - (q11EdgeS004G018082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G018082P07AtanReduced * ((q11EdgeS004G018082P07AtanIndex : Rat) / 4)) = q11EdgeS004G018082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G018082P07AtanReduced = N3.frac (134253496346875000000) (172168384603165303163) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G018082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G018082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G018082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688673538412661212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((134253496346875000000 : Int) * 4 - (3 : Int) * 172168384603165303163) * (688673538412661212652 : Int) = (20508831578004090511 : Int) * 172168384603165303163 * 4 := rfl
  have hBridge16 : (q11EdgeS004G018082P07AtanReduced - ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (20508831578004090511) (688673538412661212652) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134253496346875000000 : Int) * (3 : Int) * (172168384603165303163 : Int) = (100690122260156250000 : Int) * 172168384603165303163 * 4 := rfl
  have hBridge22 : (q11EdgeS004G018082P07AtanReduced * ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (100690122260156250000) (172168384603165303163) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 172168384603165303163 + (100690122260156250000 : Int) * 1) * (172168384603165303163 : Int) = (272858506863321553163 : Int) * 1 * 172168384603165303163 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G018082P07AtanReduced * ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (272858506863321553163) (172168384603165303163) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (688673538412661212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (172168384603165303163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1091434027453286212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272858506863321553163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20508831578004090511 : Int) * 172168384603165303163 * (1091434027453286212652 : Int) = (20508831578004090511 : Int) * 688673538412661212652 * (272858506863321553163 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P07AtanReduced - ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P07AtanReduced * ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20508831578004090511) (1091434027453286212652) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G018082P07AtanRatio = N3.frac (20508831578004090511) (1091434027453286212652) := rfl
  have hInt35 : (1091434027453286212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1091434027453286212652 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20508831578004090511 : Int) * 1091434027453286212652 = (20508831578004090511 : Int) * 1091434027453286212652 := rfl
  have hBridge38 : ((q11EdgeS004G018082P07AtanReduced - ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G018082P07AtanReduced * ((q11EdgeS004G018082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G018082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G018082P07AtanDown_exact : rdn q11EdgeS004G018082P07AtanRatio = q11EdgeS004G018082P07AtanDown := by
  have hBridge1 : q11EdgeS004G018082P07AtanRatio = N3.frac (20508831578004090511) (1091434027453286212652) := rfl
  have hInt2 : 0 < (1091434027453286212652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20660615506 : Int) * 1091434027453286212652 ≤ (20508831578004090511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737713459162121051624 rfl
  have hInt4 : (20508831578004090511 : Int) * 1099511627776 < ((20660615506 : Int)+1) * 1091434027453286212652 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353720568291165161027 rfl
  have hBridge5 : (rdn q11EdgeS004G018082P07AtanRatio) = N3.frac (20660615506) 1099511627776 := root129_rdn_cert (20660615506 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20660615506 : Int) * 549755813888 = (10330307753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G018082P07AtanRatio) = q11EdgeS004G018082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G018082P07AtanUp_exact : rup q11EdgeS004G018082P07AtanRatio = q11EdgeS004G018082P07AtanUp := by
  have hBridge1 : q11EdgeS004G018082P07AtanRatio = N3.frac (20508831578004090511) (1091434027453286212652) := rfl
  have hInt2 : 0 < (1091434027453286212652 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20660615507 : Int)-1) * 1091434027453286212652 < (20508831578004090511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737713459162121051623 rfl
  have hInt4 : (20508831578004090511 : Int) * 1099511627776 ≤ (20660615507 : Int) * 1091434027453286212652 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353720568291165161028 rfl
  have hBridge5 : (rup q11EdgeS004G018082P07AtanRatio) = N3.frac (20660615507) 1099511627776 := root129_rup_cert (20660615507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G018082P07AtanUp = N3.frac (20660615507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20660615507 : Int) * 1099511627776 = (20660615507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G018082P07AtanRatio) = q11EdgeS004G018082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G018082P07AtanH0 : Rat := ((8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G018082P07AtanH1 : Rat := ((9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G018082P07AtanH2 : Rat := ((19126817045552534924951051572431399646485584615731013785608739829172003637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G018082P07AtanH3 : Rat := ((9040558639940055509449391064727111889937940383775 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G018082P07AtanH4 : Rat := ((3323585566615785003260903 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G018082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G018082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G018082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G018082P07AtanP1 : Rat := ((106715258271691909009 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G018082P07AtanP2 : Rat := ((11388146347993908406632412064954735362081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G018082P07AtanP3 : Rat := ((1215288978761994939402483377175010813348073089596185720887729 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G018082P07AtanP4 : Rat := ((129689877243326993190474841979400572639297528927869831524498384701975938172650561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G018082P07AtanP5 : Rat := ((13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G018082P07AtanP6 : Rat := ((1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G018082P07AtanH6_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 6 0 = q11EdgeS004G018082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G018082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G018082P07AtanH5_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 5 1 = q11EdgeS004G018082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106715258271691909009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH6)) = q11EdgeS004G018082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 5 0 q11EdgeS004G018082P07AtanH6 q11EdgeS004G018082P07AtanH5 q11EdgeS004G018082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_406199166b2aa9bf : q11EdgeS004G018082P07AtanH4 = N3.frac (3323585566615785003260903) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanH4_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 4 2 = q11EdgeS004G018082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH4 = N3.frac (3323585566615785003260903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_406199166b2aa9bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106715258271691909009 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-106715258271691909009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH5) = N3.frac (-106715258271691909009) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-106715258271691909009 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323585566615785003260903 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH5)) = N3.frac (3323585566615785003260903) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323585566615785003260903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323585566615785003260903 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH5)) = q11EdgeS004G018082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 4 1 q11EdgeS004G018082P07AtanH5 q11EdgeS004G018082P07AtanH4 q11EdgeS004G018082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_194d94a18334048c : q11EdgeS004G018082P07AtanH3 = N3.frac (9040558639940055509449391064727111889937940383775) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanH3_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 3 3 = q11EdgeS004G018082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH3 = N3.frac (9040558639940055509449391064727111889937940383775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_194d94a18334048c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH4 = N3.frac (3323585566615785003260903) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_406199166b2aa9bf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-106715258271691909009 : Int) * (3323585566615785003260903 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-354677292129470990844119672127042026163175127 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH4) = N3.frac (-354677292129470990844119672127042026163175127) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-354677292129470990844119672127042026163175127 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040558639940055509449391064727111889937940383775 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH4)) = N3.frac (9040558639940055509449391064727111889937940383775) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040558639940055509449391064727111889937940383775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040558639940055509449391064727111889937940383775 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH4)) = q11EdgeS004G018082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 3 2 q11EdgeS004G018082P07AtanH4 q11EdgeS004G018082P07AtanH3 q11EdgeS004G018082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c9e429dd5bc7c52 : q11EdgeS004G018082P07AtanH2 = N3.frac (19126817045552534924951051572431399646485584615731013785608739829172003637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanH2_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 2 4 = q11EdgeS004G018082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH2 = N3.frac (19126817045552534924951051572431399646485584615731013785608739829172003637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c9e429dd5bc7c52
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH3 = N3.frac (9040558639940055509449391064727111889937940383775) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_194d94a18334048c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-106715258271691909009 : Int) * (9040558639940055509449391064727111889937940383775 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-964765550181578763618335560102981541777891025059549060355463839928975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH3) = N3.frac (-964765550181578763618335560102981541777891025059549060355463839928975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-964765550181578763618335560102981541777891025059549060355463839928975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126817045552534924951051572431399646485584615731013785608739829172003637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH3)) = N3.frac (19126817045552534924951051572431399646485584615731013785608739829172003637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126817045552534924951051572431399646485584615731013785608739829172003637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126817045552534924951051572431399646485584615731013785608739829172003637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH3)) = q11EdgeS004G018082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 2 3 q11EdgeS004G018082P07AtanH3 q11EdgeS004G018082P07AtanH2 q11EdgeS004G018082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5055c1b90db33691 : q11EdgeS004G018082P07AtanH1 = N3.frac (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanH1_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 1 5 = q11EdgeS004G018082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH1 = N3.frac (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5055c1b90db33691
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH2 = N3.frac (19126817045552534924951051572431399646485584615731013785608739829172003637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0c9e429dd5bc7c52
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106715258271691909009 : Int) * (19126817045552534924951051572431399646485584615731013785608739829172003637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-2041123220931537953442211632882418248171716161196042216780154185383900669841947561954021065733 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH2) = N3.frac (-2041123220931537953442211632882418248171716161196042216780154185383900669841947561954021065733) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-2041123220931537953442211632882418248171716161196042216780154185383900669841947561954021065733 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH2)) = N3.frac (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH2)) = q11EdgeS004G018082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 1 4 q11EdgeS004G018082P07AtanH2 q11EdgeS004G018082P07AtanH1 q11EdgeS004G018082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c470184d8e88266b : q11EdgeS004G018082P07AtanH0 = N3.frac (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanH0_exact : hsum (-q11EdgeS004G018082P07AtanDown ^ 2) 0 6 = q11EdgeS004G018082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge8 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (-106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G018082P07AtanH0 = N3.frac (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c470184d8e88266b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G018082P07AtanH1 = N3.frac (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5055c1b90db33691
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-106715258271691909009 : Int) * (9634931636500361997852222126749276536306999078065108447192723974856271502754532408986956957105147 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1028194218019231317186187145245385134374568679480380067147663246711975369998000557673788742437196578690537114769569323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH1) = N3.frac (-1028194218019231317186187145245385134374568679480380067147663246711975369998000557673788742437196578690537114769569323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1028194218019231317186187145245385134374568679480380067147663246711975369998000557673788742437196578690537114769569323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH1)) = N3.frac (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G018082P07AtanDown ^ 2)) * q11EdgeS004G018082P07AtanH1)) = q11EdgeS004G018082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G018082P07AtanDown ^ 2) 0 5 q11EdgeS004G018082P07AtanH1 q11EdgeS004G018082P07AtanH0 q11EdgeS004G018082P07AtanH1_exact hBridge33
theorem q11EdgeS004G018082P07AtanP0_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G018082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G018082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fef792da0034b5ee : q11EdgeS004G018082P07AtanP1 = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP1_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G018082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP1 = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fef792da0034b5ee
  have hBridge2 : q11EdgeS004G018082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP0 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106715258271691909009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (106715258271691909009 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP0 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 0 q11EdgeS004G018082P07AtanP0 q11EdgeS004G018082P07AtanP1 q11EdgeS004G018082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b1b4bb083da4e43 : q11EdgeS004G018082P07AtanP2 = N3.frac (11388146347993908406632412064954735362081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP2_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G018082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP2 = N3.frac (11388146347993908406632412064954735362081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b1b4bb083da4e43
  have hBridge2 : q11EdgeS004G018082P07AtanP1 = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fef792da0034b5ee
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106715258271691909009 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11388146347993908406632412064954735362081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP1 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (11388146347993908406632412064954735362081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11388146347993908406632412064954735362081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11388146347993908406632412064954735362081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP1 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 1 q11EdgeS004G018082P07AtanP1 q11EdgeS004G018082P07AtanP2 q11EdgeS004G018082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51b140337e84c134 : q11EdgeS004G018082P07AtanP3 = N3.frac (1215288978761994939402483377175010813348073089596185720887729) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP3_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G018082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP3 = N3.frac (1215288978761994939402483377175010813348073089596185720887729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51b140337e84c134
  have hBridge2 : q11EdgeS004G018082P07AtanP2 = N3.frac (11388146347993908406632412064954735362081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b1b4bb083da4e43
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11388146347993908406632412064954735362081 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1215288978761994939402483377175010813348073089596185720887729 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP2 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (1215288978761994939402483377175010813348073089596185720887729) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1215288978761994939402483377175010813348073089596185720887729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1215288978761994939402483377175010813348073089596185720887729 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP2 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 2 q11EdgeS004G018082P07AtanP2 q11EdgeS004G018082P07AtanP3 q11EdgeS004G018082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e1b59926844f6022 : q11EdgeS004G018082P07AtanP4 = N3.frac (129689877243326993190474841979400572639297528927869831524498384701975938172650561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP4_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G018082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP4 = N3.frac (129689877243326993190474841979400572639297528927869831524498384701975938172650561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e1b59926844f6022
  have hBridge2 : q11EdgeS004G018082P07AtanP3 = N3.frac (1215288978761994939402483377175010813348073089596185720887729) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_51b140337e84c134
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1215288978761994939402483377175010813348073089596185720887729 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (129689877243326993190474841979400572639297528927869831524498384701975938172650561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP3 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (129689877243326993190474841979400572639297528927869831524498384701975938172650561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129689877243326993190474841979400572639297528927869831524498384701975938172650561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (129689877243326993190474841979400572639297528927869831524498384701975938172650561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP3 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 3 q11EdgeS004G018082P07AtanP3 q11EdgeS004G018082P07AtanP4 q11EdgeS004G018082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e28be75d5a5f7130 : q11EdgeS004G018082P07AtanP5 = N3.frac (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP5_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G018082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP5 = N3.frac (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e28be75d5a5f7130
  have hBridge2 : q11EdgeS004G018082P07AtanP4 = N3.frac (129689877243326993190474841979400572639297528927869831524498384701975938172650561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e1b59926844f6022
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129689877243326993190474841979400572639297528927869831524498384701975938172650561 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP4 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP4 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 4 q11EdgeS004G018082P07AtanP4 q11EdgeS004G018082P07AtanP5 q11EdgeS004G018082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c91e744f72f1f3f8 : q11EdgeS004G018082P07AtanP6 = N3.frac (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanP6_exact : (q11EdgeS004G018082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G018082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G018082P07AtanP6 = N3.frac (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c91e744f72f1f3f8
  have hBridge2 : q11EdgeS004G018082P07AtanP5 = N3.frac (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e28be75d5a5f7130
  have hBridge3 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10330307753 : Int) * (10330307753 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (106715258271691909009 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G018082P07AtanDown ^ 2) = (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanDown) := pow_two q11EdgeS004G018082P07AtanDown
  have hBridge10 : (q11EdgeS004G018082P07AtanDown ^ 2) = N3.frac (106715258271691909009) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13839888745245659184068143090681016167121330572178611668702734034804790242703177337470923951564804049 : Int) * (106715258271691909009 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G018082P07AtanP5 * (q11EdgeS004G018082P07AtanDown ^ 2)) = N3.frac (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G018082P07AtanP5 * (q11EdgeS004G018082P07AtanDown ^ 2)) = q11EdgeS004G018082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G018082P07AtanDown ^ 2) 5 q11EdgeS004G018082P07AtanP5 q11EdgeS004G018082P07AtanP6 q11EdgeS004G018082P07AtanP5_exact hBridge19
def q11EdgeS004G018082P07AtanSeries : QI := ⟨((354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847 : Rat) / (45045 * 2 ^ 507)), ((354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G018082P07AtanShifted : QI := ⟨((1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G018082P07AtanPositive : QI := ⟨((1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G018082P07AtanValue : QI := ⟨((998913690245 : Rat) / 1099511627776), ((998913690247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_85d5fd14403c1374 : q11EdgeS004G018082P07AtanSeries.lo = N3.frac (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49bdf8e310784e73 : q11EdgeS004G018082P07AtanSeries.hi = N3.frac (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanSeries_exact : atser q11EdgeS004G018082P07AtanRatio = q11EdgeS004G018082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G018082P07AtanRatio q11EdgeS004G018082P07AtanDown q11EdgeS004G018082P07AtanUp q11EdgeS004G018082P07AtanH0 q11EdgeS004G018082P07AtanP6 q11EdgeS004G018082P07AtanSeries
    q11EdgeS004G018082P07AtanDown_exact q11EdgeS004G018082P07AtanUp_exact q11EdgeS004G018082P07AtanH0_exact q11EdgeS004G018082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07AtanDown = N3.frac (10330307753) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G018082P07AtanUp = N3.frac (20660615507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G018082P07AtanH0 = N3.frac (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c470184d8e88266b
  have hBridge7 : q11EdgeS004G018082P07AtanP6 = N3.frac (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c91e744f72f1f3f8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10330307753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10330307753 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G018082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10330307753 : Int) * (8736760699894420478797813745462602412280108411938937073017065882078819284677223424629553895940841695926587286015669946837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (90253426794225038153567027454202290271133706335533319407967322782950610613587035245963891764169032200776093159558903731299358927261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) = N3.frac (90253426794225038153567027454202290271133706335533319407967322782950610613587035245963891764169032200776093159558903731299358927261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10330307753 : Int) * (1476927301900372586875868195893009151025422589634514649586784056218703038839662696685805400356958724240183106847822777441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) = N3.frac (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat)) = N3.frac (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((90253426794225038153567027454202290271133706335533319407967322782950610613587035245963891764169032200776093159558903731299358927261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) - ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat))) = N3.frac (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((90253426794225038153567027454202290271133706335533319407967322782950610613587035245963891764169032200776093159558903731299358927261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15257113557438790567792447272639675191337870877802764121018433582292855865730027679478262932356759676519352582809691028968755800073 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (354606518370771673321452604860417394159933390250617727252496294167389128097347329445858208621444674845875217408603552669936140284185636405656661196099510737 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) + ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat))) = N3.frac (354606518370771673321452604860417394159933390250617727252496294167389128097347329445858208621444674845875217408603552669936140284185636405656661196099510737) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20660615507 : Int) * 549755813888 - (10330307753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G018082P07AtanUp - q11EdgeS004G018082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((354606518370771673321452604860417394159933390250617727252496294167389128097347329445858208621444674845875217408603552669936140284185636405656661196099510737 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) + ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P07AtanUp - q11EdgeS004G018082P07AtanDown)) = N3.frac (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G018082P07AtanSeries.lo = N3.frac (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85d5fd14403c1374
  have hBridge52 : q11EdgeS004G018082P07AtanSeries.hi = N3.frac (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49bdf8e310784e73
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) - ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat))) = q11EdgeS004G018082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanH0) + ((q11EdgeS004G018082P07AtanDown * q11EdgeS004G018082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G018082P07AtanUp - q11EdgeS004G018082P07AtanDown)) = q11EdgeS004G018082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_86c4e71f3ab0dfd1 : q11EdgeS004G018082P07AtanShifted.lo = N3.frac (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a98907e1dc26cf89 : q11EdgeS004G018082P07AtanShifted.hi = N3.frac (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanShifted_exact : atanS q11EdgeS004G018082P07AtanReduced = q11EdgeS004G018082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G018082P07AtanReduced q11EdgeS004G018082P07AtanRatio q11EdgeS004G018082P07AtanIndex q11EdgeS004G018082P07AtanSeries q11EdgeS004G018082P07AtanShifted
    q11EdgeS004G018082P07AtanIndex_exact q11EdgeS004G018082P07AtanRatio_exact q11EdgeS004G018082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G018082P07AtanSeries.lo = N3.frac (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85d5fd14403c1374
  have hBridge9 : q11EdgeS004G018082P07AtanSeries.hi = N3.frac (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_49bdf8e310784e73
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (354606518370771673321346873063464343341298588591018334303420322722205954941988671701132919130295165754056433046482320325377861170786765246825907718405004847 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G018082P07AtanSeries.lo) = N3.frac (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (354606518387937098547158643686416423361109315084900637816014803138391413894017845800244969163231685150134860455587732859433669743209739685011341470955692497 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G018082P07AtanSeries.hi) = N3.frac (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G018082P07AtanShifted.lo = N3.frac (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86c4e71f3ab0dfd1
  have hBridge21 : q11EdgeS004G018082P07AtanShifted.hi = N3.frac (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a98907e1dc26cf89
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G018082P07AtanSeries.lo) = q11EdgeS004G018082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G018082P07AtanSeries.hi) = q11EdgeS004G018082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G018082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_78042647063489ba : q11EdgeS004G018082P07AtanPositive.lo = N3.frac (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_120c37eed0014d1a : q11EdgeS004G018082P07AtanPositive.hi = N3.frac (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G018082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G018082P07AtanPositive_exact : atanP q11EdgeS004G018082P07AtanMagnitude = q11EdgeS004G018082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G018082P07AtanMagnitude q11EdgeS004G018082P07AtanReduced q11EdgeS004G018082P07AtanShifted q11EdgeS004G018082P07AtanPositive
    q11EdgeS004G018082P07AtanReduced_exact q11EdgeS004G018082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07AtanMagnitude = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (134253496346875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134253496346874999999 rfl
  have hInt7 : (1 : Int) * 134253496346875000000 < (172168384603165303163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37914888256290303162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G018082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G018082P07AtanShifted.lo = N3.frac (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_86c4e71f3ab0dfd1
  have hBridge24 : q11EdgeS004G018082P07AtanShifted.hi = N3.frac (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a98907e1dc26cf89
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1192071834143348294792678010836850346403049820142436075222678409075971103841804579635344699899355839207172913164572143936326396770169495248005198517188163708671792511479553 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P07AtanShifted.hi) = N3.frac (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1192071834141711272274073221555545477803324289983414411404273342923438648379097026140163996313645815731750798718253096229036691018721980218745751587098910110091321521180927 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P07AtanShifted.lo) = N3.frac (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G018082P07AtanPositive.lo = N3.frac (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78042647063489ba
  have hBridge46 : q11EdgeS004G018082P07AtanPositive.hi = N3.frac (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120c37eed0014d1a
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G018082P07AtanShifted.hi) = q11EdgeS004G018082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G018082P07AtanShifted.lo) = q11EdgeS004G018082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G018082P07AtanValue_exact : atanI q11EdgeS004G018082P07AtanArgument = q11EdgeS004G018082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G018082P07AtanArgument q11EdgeS004G018082P07AtanMagnitude q11EdgeS004G018082P07AtanPositive q11EdgeS004G018082P07AtanValue
    q11EdgeS004G018082P07AtanMagnitude_exact q11EdgeS004G018082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07AtanArgument = N3.frac (172168384603165303163) (134253496346875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (134253496346875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134253496346874999999 rfl
  have hInt7 : (0 : Int) * 134253496346875000000 ≤ (172168384603165303163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172168384603165303163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G018082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G018082P07AtanPositive.lo = N3.frac (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_78042647063489ba
  have hBridge10 : q11EdgeS004G018082P07AtanPositive.hi = N3.frac (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_120c37eed0014d1a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (998913690245 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 823024733408802281455937588418108764460073760627414469831553930868729799170911927569853625245896813388225589433230364193041946841755596564960411786240297478395831204708352 rfl
  have hInt13 : (1635244203266380334354412886119375051171343833901988553425732519472932357362382633817854268325728066003603066571493907627422286757629832804619773648170105840093456479260927 : Int) * 1099511627776 < ((998913690245 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 976900558738191255345138215947115891443229962077783936446215352284228536510833254616631986434039133375222783205025780809523865183505725823799152731135702521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G018082P07AtanPositive.lo) = N3.frac (998913690245) 1099511627776 := root129_rdn_cert (998913690245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((998913690247 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 823024745294121790990521091014402648355143193645468836088272407505132279834309682449073197518045018639845386597753366264738820876802154486433703466140346286329696782123007 rfl
  have hInt17 : (1635244203268017356882017301861414887455074743082836340523654104238990804856479033728799763589846815389957609076212635068529234372268628558892049638385666050617725292146433 : Int) * 1099511627776 ≤ (998913690247 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 976900546852871745810554713350822007548160529059729570189496875647826055847435499737412414161890928123602986040502778737826991148459167902325861051235653713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G018082P07AtanPositive.hi) = N3.frac (998913690247) 1099511627776 := root129_rup_cert (998913690247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G018082P07AtanValue.lo = N3.frac (998913690245) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G018082P07AtanValue.hi = N3.frac (998913690247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998913690245 : Int) * 1099511627776 = (998913690245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G018082P07AtanPositive.lo) = q11EdgeS004G018082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (998913690247 : Int) * 1099511627776 = (998913690247 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G018082P07AtanPositive.hi) = q11EdgeS004G018082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G018082P07 : EV := ⟨⟨((-47125636451 : Rat) / 549755813888), ((-23562818219 : Rat) / 274877906944)⟩, ⟨((6968739905 : Rat) / 34359738368), ((27874959623 : Rat) / 137438953472)⟩, ⟨((998913690245 : Rat) / 1099511627776), ((998913690247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G018082P07AtU_exact : edge q11EdgeS004G018082P07U q11EdgeS004G018082Y = q11EdgeS004G018082P07 := by
  refine q11Edge082_exact q11EdgeS004G018082P07U q11EdgeS004G018082Y q11EdgeS004G018082P07LogArgument q11EdgeS004G018082P07AtanArgument q11EdgeS004G018082P07LogValue q11EdgeS004G018082P07AtanValue q11EdgeS004G018082P07
    q11EdgeS004G018082P07LogArgument_exact q11EdgeS004G018082P07AtanArgument_exact q11EdgeS004G018082P07LogValue_exact q11EdgeS004G018082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G018082P07U = N3.frac (172168384603165303163) (178246836101658325625) := rfl
  have hBridge5 : q11EdgeS004G018082Y = N3.frac (214805594155000000) (285194937762653321) := rfl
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
  have hInt17 : 0 < (178246836101658325625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178246836101658325624 rfl
  have hInt18 : (0 : Int) * 178246836101658325625 ≤ (172168384603165303163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172168384603165303163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G018082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (285194937762653321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285194937762653320 rfl
  have hInt22 : (0 : Int) * 285194937762653321 ≤ (214805594155000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214805594155000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G018082P07LogValue.lo = N3.frac (6968739905) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G018082P07LogValue.hi = N3.frac (27874959623) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (6968739905 : Int) * (34359738368 : Int) = (6968739905 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) = N3.frac (6968739905) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (27874959623 : Int) * (137438953472 : Int) = (27874959623 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) = N3.frac (27874959623) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G018082P07AtanValue.lo = N3.frac (998913690245) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G018082P07AtanValue.hi = N3.frac (998913690247) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((6968739905 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-27390998463 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) - (1 : Rat)) = N3.frac (-27390998463) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6124514653376757119403950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (172168384603165303163 : Int) * (-27390998463 : Int) * (6124514653376757119403950080000 : Int) = (-4715863958042493683872662038469 : Int) * 178246836101658325625 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) - (1 : Rat))) = N3.frac (-4715863958042493683872662038469) (6124514653376757119403950080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (214805594155000000 : Int) * (998913690245 : Int) * (4899611722701405695523160064 : Int) = (3352691386603763320593359375 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.lo) = N3.frac (3352691386603763320593359375) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6124514653376757119403950080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (471116511798212086107996160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4715863958042493683872662038469 : Int) * 4899611722701405695523160064 + (3352691386603763320593359375 : Int) * 6124514653376757119403950080000) * (471116511798212086107996160000 : Int) = (-40384594214445348702381755363 : Int) * 6124514653376757119403950080000 * 4899611722701405695523160064 := rfl
  have hBridge57 : ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.lo)) = N3.frac (-40384594214445348702381755363) (471116511798212086107996160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((27874959623 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-109563993849 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) - (1 : Rat)) = N3.frac (-109563993849) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (178246836101658325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (24498058613507028477615800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (172168384603165303163 : Int) * (-109563993849 : Int) * (24498058613507028477615800320000 : Int) = (-18863455831653469581681152244387 : Int) * 178246836101658325625 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) - (1 : Rat))) = N3.frac (-18863455831653469581681152244387) (24498058613507028477615800320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (285194937762653321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (214805594155000000 : Int) * (998913690247 : Int) * (4899611722701405695523160064 : Int) = (3352691386610475995410703125 : Int) * 285194937762653321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.hi) = N3.frac (3352691386610475995410703125) (4899611722701405695523160064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (24498058613507028477615800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4899611722701405695523160064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (24498058613507028477615800320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-18863455831653469581681152244387 : Int) * 4899611722701405695523160064 + (3352691386610475995410703125 : Int) * 24498058613507028477615800320000) * (24498058613507028477615800320000 : Int) = (-2099998898601089604627636619387 : Int) * 24498058613507028477615800320000 * 4899611722701405695523160064 := rfl
  have hBridge77 : ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.hi)) = N3.frac (-2099998898601089604627636619387) (24498058613507028477615800320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (471116511798212086107996160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-94251272902 : Int) * 471116511798212086107996160000 ≤ (-40384594214445348702381755363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333552718691775913191708557312 rfl
  have hInt80 : (-40384594214445348702381755363 : Int) * 1099511627776 < ((-94251272902 : Int)+1) * 471116511798212086107996160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137563793106436172916287602687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.lo))) = N3.frac (-94251272902) 1099511627776 := root129_rdn_cert (-94251272902 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (24498058613507028477615800320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-94251272876 : Int)-1) * 24498058613507028477615800320000 < (-2099998898601089604627636619387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9700018529811680589037791346687 rfl
  have hInt84 : (-2099998898601089604627636619387 : Int) * 1099511627776 ≤ (-94251272876 : Int) * 24498058613507028477615800320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14798040083695347888578008973312 rfl
  have hBridge85 : (rup ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.hi))) = N3.frac (-94251272876) 1099511627776 := root129_rup_cert (-94251272876 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G018082P07.g.lo = N3.frac (-47125636451) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-94251272902 : Int) * 549755813888 = (-47125636451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.lo))) = q11EdgeS004G018082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G018082P07.g.hi = N3.frac (-23562818219) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-94251272876 : Int) * 274877906944 = (-23562818219 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G018082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G018082Y * q11EdgeS004G018082P07AtanValue.hi))) = q11EdgeS004G018082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G018082P07.l.lo = N3.frac (6968739905) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6968739905 : Int) * 34359738368 = (6968739905 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.lo) = q11EdgeS004G018082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G018082P07.l.hi = N3.frac (27874959623) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (27874959623 : Int) * 137438953472 = (27874959623 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G018082P07LogValue.hi) = q11EdgeS004G018082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G018082P07.a.lo = N3.frac (998913690245) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (998913690245 : Int) * 1099511627776 = (998913690245 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G018082P07AtanValue.lo = q11EdgeS004G018082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G018082P07.a.hi = N3.frac (998913690247) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (998913690247 : Int) * 1099511627776 = (998913690247 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G018082P07AtanValue.hi = q11EdgeS004G018082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G018082P07_exact : edge (q11EdgeS004G018082X - pinnedEdge 7) q11EdgeS004G018082Y = q11EdgeS004G018082P07 := by
  rw [q11EdgeS004G018082P07U_exact]
  exact q11EdgeS004G018082P07AtU_exact

end Li2Lean.P0.Q11Data
end
