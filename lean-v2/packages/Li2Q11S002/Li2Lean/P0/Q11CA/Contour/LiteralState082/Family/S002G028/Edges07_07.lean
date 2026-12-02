/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G028.Coordinates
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
def q11EdgeS002G028082P07U : Rat := ((12427030366938606107 : Rat) / 9833568466171105625)
def q11EdgeS002G028082P07LogArgument : Rat := ((157910598691477304331795423310597695449 : Rat) / 96699068778874750912739719634906640625)
def q11EdgeS002G028082P07AtanArgument : Rat := ((12427030366938606107 : Rat) / 1865345799218750000)
theorem q11EdgeS002G028082P07U_exact : q11EdgeS002G028082X - pinnedEdge 7 = q11EdgeS002G028082P07U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (36 : Int) * 78668547729368845000) * (9833568466171105625 : Int) = (12427030366938606107 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 7) = N3.frac (12427030366938606107) (9833568466171105625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P07U = N3.frac (12427030366938606107) (9833568466171105625) := rfl
  have hInt9 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12427030366938606107 : Int) * 9833568466171105625 = (12427030366938606107 : Int) * 9833568466171105625 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 7) = q11EdgeS002G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P07LogArgument_exact : q11EdgeS002G028082P07U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P07LogArgument := by
  have hBridge1 : q11EdgeS002G028082P07U = N3.frac (12427030366938606107) (9833568466171105625) := rfl
  have hInt2 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12427030366938606107 : Int) * (12427030366938606107 : Int) * (96699068778874750912739719634906640625 : Int) = (154431083740814267143685071748097695449 : Int) * 9833568466171105625 * 9833568466171105625 := rfl
  have hBridge6 : (q11EdgeS002G028082P07U * q11EdgeS002G028082P07U) = N3.frac (154431083740814267143685071748097695449) (96699068778874750912739719634906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07U ^ 2) = (q11EdgeS002G028082P07U * q11EdgeS002G028082P07U) := pow_two q11EdgeS002G028082P07U
  have hBridge8 : (q11EdgeS002G028082P07U ^ 2) = N3.frac (154431083740814267143685071748097695449) (96699068778874750912739719634906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((154431083740814267143685071748097695449 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 96699068778874750912739719634906640625) * (96699068778874750912739719634906640625 : Int) = (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P07U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P07LogArgument = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := rfl
  have hInt23 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 = (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 := rfl
  have hBridge26 : ((q11EdgeS002G028082P07U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P07AtanArgument_exact : q11EdgeS002G028082P07U / q11EdgeS002G028082Y = q11EdgeS002G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P07U = N3.frac (12427030366938606107) (9833568466171105625) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12427030366938606107 : Int) * 15733709545873769 * (1865345799218750000 : Int) = (12427030366938606107 : Int) * 9833568466171105625 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P07U / q11EdgeS002G028082Y) = N3.frac (12427030366938606107) (1865345799218750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P07AtanArgument = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hInt10 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12427030366938606107 : Int) * 1865345799218750000 = (12427030366938606107 : Int) * 1865345799218750000 := rfl
  have hBridge13 : (q11EdgeS002G028082P07U / q11EdgeS002G028082Y) = q11EdgeS002G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P07LogK : Int := 1
def q11EdgeS002G028082P07LogDown : Rat := ((897757039457 : Rat) / 1099511627776)
def q11EdgeS002G028082P07LogUp : Rat := ((448878519729 : Rat) / 549755813888)
def q11EdgeS002G028082P07LogY : Rat := ((-201754588319 : Rat) / 1997268667233)
theorem q11EdgeS002G028082P07LogK_exact : logRed q11EdgeS002G028082P07LogArgument = q11EdgeS002G028082P07LogK := by
  have hBridge1 : q11EdgeS002G028082P07LogArgument = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := rfl
  have hInt2 : (96699068778874750912739719634906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42706048083859215484425813073895382326 : Int) * 157910598691477304331795423310597695449 + (69739426716614758478819689600777980215 : Int) * 96699068778874750912739719634906640625 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P07LogArgument.num = (157910598691477304331795423310597695449 : Int) ∧ q11EdgeS002G028082P07LogArgument.den = (96699068778874750912739719634906640625 : Nat) := N3.canonical hInt2 (-42706048083859215484425813073895382326) (69739426716614758478819689600777980215) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157910598691477304331795423310597695449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157910598691477304331795423310597695449 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157910598691477304331795423310597695449 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96699068778874750912739719634906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96699068778874750912739719634906640625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96699068778874750912739719634906640625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157910598691477304331795423310597695449 : Int) * 1 * (96699068778874750912739719634906640625 : Int) = (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P07LogArgument / pow2z (0 : Int)) = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96699068778874750912739719634906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96699068778874750912739719634906640624 rfl
  have hInt41 : (4 : Int) * 96699068778874750912739719634906640625 < (157910598691477304331795423310597695449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86935520958932909344427391392166523846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157910598691477304331795423310597695449 : Int) - (Nat.log2 96699068778874750912739719634906640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G028082P07LogDown_exact : rdn (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK) = q11EdgeS002G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogArgument = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := rfl
  have hInt10 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193398137557749501825479439269813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157910598691477304331795423310597695449 : Int) * 1 * (193398137557749501825479439269813281250 : Int) = (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK) = N3.frac (157910598691477304331795423310597695449) (193398137557749501825479439269813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193398137557749501825479439269813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (897757039457 : Int) * 193398137557749501825479439269813281250 ≤ (157910598691477304331795423310597695449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6073377553883388370249750425408910174 rfl
  have hInt18 : (157910598691477304331795423310597695449 : Int) * 1099511627776 < ((897757039457 : Int)+1) * 193398137557749501825479439269813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187324760003866113455229688844404371075 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK)) = N3.frac (897757039457) 1099511627776 := root129_rdn_cert (897757039457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P07LogDown = N3.frac (897757039457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897757039457 : Int) * 1099511627776 = (897757039457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK)) = q11EdgeS002G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P07LogUp_exact : rup (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK) = q11EdgeS002G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogArgument = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := rfl
  have hInt10 : (96699068778874750912739719634906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (193398137557749501825479439269813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157910598691477304331795423310597695449 : Int) * 1 * (193398137557749501825479439269813281250 : Int) = (157910598691477304331795423310597695449 : Int) * 96699068778874750912739719634906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK) = N3.frac (157910598691477304331795423310597695449) (193398137557749501825479439269813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (193398137557749501825479439269813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((897757039458 : Int)-1) * 193398137557749501825479439269813281250 < (157910598691477304331795423310597695449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6073377553883388370249750425408910173 rfl
  have hInt18 : (157910598691477304331795423310597695449 : Int) * 1099511627776 ≤ (897757039458 : Int) * 193398137557749501825479439269813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187324760003866113455229688844404371076 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK)) = N3.frac (897757039458) 1099511627776 := root129_rup_cert (897757039458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P07LogUp = N3.frac (448878519729) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (897757039458 : Int) * 549755813888 = (448878519729 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P07LogArgument / pow2z q11EdgeS002G028082P07LogK)) = q11EdgeS002G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P07LogY_exact : logCoordinate q11EdgeS002G028082P07LogDown = q11EdgeS002G028082P07LogY := by
  have hBridge1 : q11EdgeS002G028082P07LogDown = N3.frac (897757039457) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((897757039457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-201754588319 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P07LogDown - (1 : Rat)) = N3.frac (-201754588319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((897757039457 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1997268667233 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P07LogDown + (1 : Rat)) = N3.frac (1997268667233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-201754588319 : Int) * 1099511627776 * (1997268667233 : Int) = (-201754588319 : Int) * 1099511627776 * (1997268667233 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P07LogDown - (1 : Rat)) / (q11EdgeS002G028082P07LogDown + (1 : Rat))) = N3.frac (-201754588319) (1997268667233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P07LogDown = ((q11EdgeS002G028082P07LogDown - (1 : Rat)) / (q11EdgeS002G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P07LogDown = N3.frac (-201754588319) (1997268667233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt23 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-201754588319 : Int) * 1997268667233 = (-201754588319 : Int) * 1997268667233 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P07LogDown = q11EdgeS002G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P07LogH0 : Rat := ((6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716 : Rat) / 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855)
def q11EdgeS002G028082P07LogH1 : Rat := ((518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101 : Rat) / 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695)
def q11EdgeS002G028082P07LogH2 : Rat := ((78153456173615859788151564689463444177775379143356504157707451790760143776 : Rat) / 387917269023537827063733542232228890579189599180014620846629330280218656255)
def q11EdgeS002G028082P07LogH3 : Rat := ((2800656305033975189089935413627822299217047661705 : Rat) / 19448948728965834802577566768962583191281761391859)
def q11EdgeS002G028082P07LogH4 : Rat := ((546249970930709228491988 : Rat) / 4875544824468613885182131)
def q11EdgeS002G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P07LogP1 : Rat := ((40704913907769171245761 : Rat) / 3989082129110684087876289)
def q11EdgeS002G028082P07LogP2 : Rat := ((1656890016238900103326474511801759528660469121 : Rat) / 15912776232790228474836190992787568065594168411521)
def q11EdgeS002G028082P07LogP3 : Rat := ((67443565465646692808156987628984533085576068277868490964394242646081 : Rat) / 63477371294760735337701852365273818458412843502184210683993890409490325569)
def q11EdgeS002G028082P07LogP4 : Rat := ((2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641 : Rat) / 253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441)
def q11EdgeS002G028082P07LogP5 : Rat := ((111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801 : Rat) / 1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449)
def q11EdgeS002G028082P07LogP6 : Rat := ((4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561 : Rat) / 4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761)
theorem q11EdgeS002G028082P07LogH6_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 6 0 = q11EdgeS002G028082P07LogH6 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P07LogH5_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 5 1 = q11EdgeS002G028082P07LogH5 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3989082129110684087876289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH6)) = q11EdgeS002G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 5 0 q11EdgeS002G028082P07LogH6 q11EdgeS002G028082P07LogH5 q11EdgeS002G028082P07LogH6_exact hBridge32
theorem q11EdgeS002G028082P07LogH4_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 4 2 = q11EdgeS002G028082P07LogH4 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH4 = N3.frac (546249970930709228491988) (4875544824468613885182131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43879903420217524966639179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (1 : Int) * (43879903420217524966639179 : Int) = (40704913907769171245761 : Int) * 3989082129110684087876289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH5) = N3.frac (40704913907769171245761) (43879903420217524966639179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43879903420217524966639179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4875544824468613885182131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43879903420217524966639179 + (40704913907769171245761 : Int) * 9) * (4875544824468613885182131 : Int) = (546249970930709228491988 : Int) * 9 * 43879903420217524966639179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH5)) = N3.frac (546249970930709228491988) (4875544824468613885182131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4875544824468613885182131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4875544824468613885182131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (546249970930709228491988 : Int) * 4875544824468613885182131 = (546249970930709228491988 : Int) * 4875544824468613885182131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH5)) = q11EdgeS002G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 4 1 q11EdgeS002G028082P07LogH5 q11EdgeS002G028082P07LogH4 q11EdgeS002G028082P07LogH5_exact hBridge32
theorem q11EdgeS002G028082P07LogH3_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 3 3 = q11EdgeS002G028082P07LogH3 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH3 = N3.frac (2800656305033975189089935413627822299217047661705) (19448948728965834802577566768962583191281761391859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH4 = N3.frac (546249970930709228491988) (4875544824468613885182131) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4875544824468613885182131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (546249970930709228491988 : Int) * (19448948728965834802577566768962583191281761391859 : Int) = (22235058038855931578854446633167557605367462868 : Int) * 3989082129110684087876289 * 4875544824468613885182131 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH4) = N3.frac (22235058038855931578854446633167557605367462868) (19448948728965834802577566768962583191281761391859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19448948728965834802577566768962583191281761391859 + (22235058038855931578854446633167557605367462868 : Int) * 7) * (19448948728965834802577566768962583191281761391859 : Int) = (2800656305033975189089935413627822299217047661705 : Int) * 7 * 19448948728965834802577566768962583191281761391859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH4)) = N3.frac (2800656305033975189089935413627822299217047661705) (19448948728965834802577566768962583191281761391859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2800656305033975189089935413627822299217047661705 : Int) * 19448948728965834802577566768962583191281761391859 = (2800656305033975189089935413627822299217047661705 : Int) * 19448948728965834802577566768962583191281761391859 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH4)) = q11EdgeS002G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 3 2 q11EdgeS002G028082P07LogH4 q11EdgeS002G028082P07LogH3 q11EdgeS002G028082P07LogH4_exact hBridge32
theorem q11EdgeS002G028082P07LogH2_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 2 4 = q11EdgeS002G028082P07LogH2 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH2 = N3.frac (78153456173615859788151564689463444177775379143356504157707451790760143776) (387917269023537827063733542232228890579189599180014620846629330280218656255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH3 = N3.frac (2800656305033975189089935413627822299217047661705) (19448948728965834802577566768962583191281761391859) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19448948728965834802577566768962583191281761391859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77583453804707565412746708446445778115837919836002924169325866056043731251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (2800656305033975189089935413627822299217047661705 : Int) * (77583453804707565412746708446445778115837919836002924169325866056043731251 : Int) = (114000473781658875080971248603533212387491861470715997676317146943282505 : Int) * 3989082129110684087876289 * 19448948728965834802577566768962583191281761391859 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH3) = N3.frac (114000473781658875080971248603533212387491861470715997676317146943282505) (77583453804707565412746708446445778115837919836002924169325866056043731251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77583453804707565412746708446445778115837919836002924169325866056043731251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387917269023537827063733542232228890579189599180014620846629330280218656255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77583453804707565412746708446445778115837919836002924169325866056043731251 + (114000473781658875080971248603533212387491861470715997676317146943282505 : Int) * 5) * (387917269023537827063733542232228890579189599180014620846629330280218656255 : Int) = (78153456173615859788151564689463444177775379143356504157707451790760143776 : Int) * 5 * 77583453804707565412746708446445778115837919836002924169325866056043731251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH3)) = N3.frac (78153456173615859788151564689463444177775379143356504157707451790760143776) (387917269023537827063733542232228890579189599180014620846629330280218656255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387917269023537827063733542232228890579189599180014620846629330280218656255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387917269023537827063733542232228890579189599180014620846629330280218656255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78153456173615859788151564689463444177775379143356504157707451790760143776 : Int) * 387917269023537827063733542232228890579189599180014620846629330280218656255 = (78153456173615859788151564689463444177775379143356504157707451790760143776 : Int) * 387917269023537827063733542232228890579189599180014620846629330280218656255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH3)) = q11EdgeS002G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 2 3 q11EdgeS002G028082P07LogH3 q11EdgeS002G028082P07LogH2 q11EdgeS002G028082P07LogH3_exact hBridge32
theorem q11EdgeS002G028082P07LogH1_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 1 5 = q11EdgeS002G028082P07LogH1 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH1 = N3.frac (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101) (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH2 = N3.frac (78153456173615859788151564689463444177775379143356504157707451790760143776) (387917269023537827063733542232228890579189599180014620846629330280218656255) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387917269023537827063733542232228890579189599180014620846629330280218656255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (78153456173615859788151564689463444177775379143356504157707451790760143776 : Int) * (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) = (3181229705141644608812080526525070329839723187283499083473298994945170447192713722929333390533536 : Int) * 3989082129110684087876289 * 387917269023537827063733542232228890579189599180014620846629330280218656255 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH2) = N3.frac (3181229705141644608812080526525070329839723187283499083473298994945170447192713722929333390533536) (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 + (3181229705141644608812080526525070329839723187283499083473298994945170447192713722929333390533536 : Int) * 3) * (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) = (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101 : Int) * 3 * 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH2)) = N3.frac (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101) (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101 : Int) * 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 = (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101 : Int) * 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH2)) = q11EdgeS002G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 1 4 q11EdgeS002G028082P07LogH2 q11EdgeS002G028082P07LogH1 q11EdgeS002G028082P07LogH2_exact hBridge32
theorem q11EdgeS002G028082P07LogH0_exact : hsum (q11EdgeS002G028082P07LogY ^ 2) 0 6 = q11EdgeS002G028082P07LogH0 := by
  have hBridge1 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt2 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge6 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge8 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P07LogH0 = N3.frac (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716) (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P07LogH1 = N3.frac (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101) (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695) := rfl
  have hInt19 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40704913907769171245761 : Int) * (518992511516880409738399853523302141036521019223812666503434383307936827252450711131220680142546101 : Int) * (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) = (21125545500071517172240519474146365400693618063164645946472240710343744283699624104853721733341374889069374506564543327861 : Int) * 3989082129110684087876289 * 1547433845435216295388763318990331212120043888109587502259883252938974970415773992224874040256037695 := rfl
  have hBridge23 : ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH1) = N3.frac (21125545500071517172240519474146365400693618063164645946472240710343744283699624104853721733341374889069374506564543327861) (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 + (21125545500071517172240519474146365400693618063164645946472240710343744283699624104853721733341374889069374506564543327861 : Int) * 1) * (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) = (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716 : Int) * 1 * 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH1)) = N3.frac (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716) (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716 : Int) * 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 = (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716 : Int) * 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P07LogY ^ 2) * q11EdgeS002G028082P07LogH1)) = q11EdgeS002G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 0 5 q11EdgeS002G028082P07LogH1 q11EdgeS002G028082P07LogH0 q11EdgeS002G028082P07LogH1_exact hBridge32
theorem q11EdgeS002G028082P07LogP0_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P07LogP0 := by
  have hBridge1 : q11EdgeS002G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P07LogP1_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P07LogP1 := by
  have hBridge1 : q11EdgeS002G028082P07LogP1 = N3.frac (40704913907769171245761) (3989082129110684087876289) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40704913907769171245761 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP0 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40704913907769171245761 : Int) * 3989082129110684087876289 = (40704913907769171245761 : Int) * 3989082129110684087876289 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP0 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 0 q11EdgeS002G028082P07LogP0 q11EdgeS002G028082P07LogP1 q11EdgeS002G028082P07LogP0_exact hBridge19
theorem q11EdgeS002G028082P07LogP2_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P07LogP2 := by
  have hBridge1 : q11EdgeS002G028082P07LogP2 = N3.frac (1656890016238900103326474511801759528660469121) (15912776232790228474836190992787568065594168411521) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP1 = N3.frac (40704913907769171245761) (3989082129110684087876289) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15912776232790228474836190992787568065594168411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40704913907769171245761 : Int) * (40704913907769171245761 : Int) * (15912776232790228474836190992787568065594168411521 : Int) = (1656890016238900103326474511801759528660469121 : Int) * 3989082129110684087876289 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP1 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (1656890016238900103326474511801759528660469121) (15912776232790228474836190992787568065594168411521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15912776232790228474836190992787568065594168411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15912776232790228474836190992787568065594168411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1656890016238900103326474511801759528660469121 : Int) * 15912776232790228474836190992787568065594168411521 = (1656890016238900103326474511801759528660469121 : Int) * 15912776232790228474836190992787568065594168411521 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP1 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 1 q11EdgeS002G028082P07LogP1 q11EdgeS002G028082P07LogP2 q11EdgeS002G028082P07LogP1_exact hBridge19
theorem q11EdgeS002G028082P07LogP3_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P07LogP3 := by
  have hBridge1 : q11EdgeS002G028082P07LogP3 = N3.frac (67443565465646692808156987628984533085576068277868490964394242646081) (63477371294760735337701852365273818458412843502184210683993890409490325569) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP2 = N3.frac (1656890016238900103326474511801759528660469121) (15912776232790228474836190992787568065594168411521) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (15912776232790228474836190992787568065594168411521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63477371294760735337701852365273818458412843502184210683993890409490325569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1656890016238900103326474511801759528660469121 : Int) * (40704913907769171245761 : Int) * (63477371294760735337701852365273818458412843502184210683993890409490325569 : Int) = (67443565465646692808156987628984533085576068277868490964394242646081 : Int) * 15912776232790228474836190992787568065594168411521 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP2 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (67443565465646692808156987628984533085576068277868490964394242646081) (63477371294760735337701852365273818458412843502184210683993890409490325569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63477371294760735337701852365273818458412843502184210683993890409490325569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63477371294760735337701852365273818458412843502184210683993890409490325569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67443565465646692808156987628984533085576068277868490964394242646081 : Int) * 63477371294760735337701852365273818458412843502184210683993890409490325569 = (67443565465646692808156987628984533085576068277868490964394242646081 : Int) * 63477371294760735337701852365273818458412843502184210683993890409490325569 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP2 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 2 q11EdgeS002G028082P07LogP2 q11EdgeS002G028082P07LogP3 q11EdgeS002G028082P07LogP2_exact hBridge19
theorem q11EdgeS002G028082P07LogP4_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P07LogP4 := by
  have hBridge1 : q11EdgeS002G028082P07LogP4 = N3.frac (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641) (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP3 = N3.frac (67443565465646692808156987628984533085576068277868490964394242646081) (63477371294760735337701852365273818458412843502184210683993890409490325569) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (63477371294760735337701852365273818458412843502184210683993890409490325569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67443565465646692808156987628984533085576068277868490964394242646081 : Int) * (40704913907769171245761 : Int) * (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 : Int) = (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641 : Int) * 63477371294760735337701852365273818458412843502184210683993890409490325569 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP3 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641) (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641 : Int) * 253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 = (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641 : Int) * 253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP3 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 3 q11EdgeS002G028082P07LogP3 q11EdgeS002G028082P07LogP4 q11EdgeS002G028082P07LogP3_exact hBridge19
theorem q11EdgeS002G028082P07LogP5_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P07LogP5 := by
  have hBridge1 : q11EdgeS002G028082P07LogP5 = N3.frac (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801) (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP4 = N3.frac (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641) (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2745284525912142648103081273535019266640010021735024143831291550416007267859289235794512641 : Int) * (40704913907769171245761 : Int) * (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 : Int) = (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801 : Int) * 253216447434853575609070361289326925619643545327023409460708168662741358795308471454979388405533441 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP4 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801) (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801 : Int) * 1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 = (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801 : Int) * 1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP4 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 4 q11EdgeS002G028082P07LogP4 q11EdgeS002G028082P07LogP5 q11EdgeS002G028082P07LogP4_exact hBridge19
theorem q11EdgeS002G028082P07LogP6_exact : (q11EdgeS002G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P07LogP6 := by
  have hBridge1 : q11EdgeS002G028082P07LogP6 = N3.frac (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561) (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761) := rfl
  have hBridge2 : q11EdgeS002G028082P07LogP5 = N3.frac (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801) (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449) := rfl
  have hBridge3 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hInt4 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge8 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge10 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge9.trans hBridge8
  have hInt11 : (1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111746570279584671055703159146145061264875446265921989678362560899656252838145729981242419312080281347685832164801 : Int) * (40704913907769171245761 : Int) * (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 : Int) = (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561 : Int) * 1010101205259269321713493916024043264202798269444820700848637008491717044994334031148068006955605274557273176951549860480449 * 3989082129110684087876289 := rfl
  have hBridge15 : (q11EdgeS002G028082P07LogP5 * (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561) (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561 : Int) * 4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 = (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561 : Int) * 4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 := rfl
  have hBridge19 : (q11EdgeS002G028082P07LogP5 * (q11EdgeS002G028082P07LogY ^ 2)) = q11EdgeS002G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07LogY ^ 2) 5 q11EdgeS002G028082P07LogP5 q11EdgeS002G028082P07LogP6 q11EdgeS002G028082P07LogP5_exact hBridge19
def q11EdgeS002G028082P07LogPositive : QI := ⟨((269614143133 : Rat) / 549755813888), ((539228286269 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P07LogPositive_exact : logPos q11EdgeS002G028082P07LogArgument q11EdgeS002G028082P07LogK = q11EdgeS002G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P07LogArgument q11EdgeS002G028082P07LogK q11EdgeS002G028082P07LogDown q11EdgeS002G028082P07LogUp q11EdgeS002G028082P07LogY q11EdgeS002G028082P07LogH0 q11EdgeS002G028082P07LogP6 q11EdgeS002G028082P07LogPositive
    q11EdgeS002G028082P07LogDown_exact q11EdgeS002G028082P07LogUp_exact q11EdgeS002G028082P07LogY_exact q11EdgeS002G028082P07LogH0_exact q11EdgeS002G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07LogDown = N3.frac (897757039457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P07LogUp = N3.frac (448878519729) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P07LogY = N3.frac (-201754588319) (1997268667233) := rfl
  have hBridge7 : q11EdgeS002G028082P07LogH0 = N3.frac (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716) (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855) := rfl
  have hBridge8 : q11EdgeS002G028082P07LogP6 = N3.frac (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561) (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (897757039457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 897757039456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1997268667233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997268667232 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-201754588319 : Int) * 1 < (0 : Int) * 1997268667233 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201754588318 rfl
  have hBridge16 : q11EdgeS002G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082P07LogY) = N3.frac (201754588319) (1997268667233) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-201754588319) (1997268667233))
  have hInt18 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-201754588319 : Int) * (6193966244306717372088036672954410757751127486892624484465920625937503463693518703343047097573151386072405455877147024041716 : Int) * (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) = (-1249661109681884340971907380376891583885303564376106521420881426471351804740122429181503156201898981884502393076543316875772407062315404 : Int) * 1997268667233 * 6172840698806645854915796153480264392350433868829459838519448385227159719409819079238193375839810011183336081370582480713855 := rfl
  have hBridge22 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0) = N3.frac (-1249661109681884340971907380376891583885303564376106521420881426471351804740122429181503156201898981884502393076543316875772407062315404) (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1249661109681884340971907380376891583885303564376106521420881426471351804740122429181503156201898981884502393076543316875772407062315404 : Int) * (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) = (-2499322219363768681943814760753783167770607128752213042841762852942703609480244858363006312403797963769004786153086633751544814124630808 : Int) * 1 * 12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) = N3.frac (-2499322219363768681943814760753783167770607128752213042841762852942703609480244858363006312403797963769004786153086633751544814124630808) (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8047747764466051059314439394776762931228679427314705090206718011394094463152434360744924278389948197190101277468692150138750564180398763158647267035714182073313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201754588319 : Int) * (4548634522718971203710779173893348947664259201166481131232750694634702152344757173318331146025556976154700046592519024288156948624658561 : Int) * (8047747764466051059314439394776762931228679427314705090206718011394094463152434360744924278389948197190101277468692150138750564180398763158647267035714182073313 : Int) = (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 1997268667233 * 4029376666492914193412112636778144923884379777360040366608238893467993708316855013631021459474946140099057002242358748531992554295873554605615173761 := rfl
  have hBridge32 : ((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) = N3.frac (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959) (8047747764466051059314439394776762931228679427314705090206718011394094463152434360744924278389948197190101277468692150138750564180398763158647267035714182073313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1997268667233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-201754588319 : Int) * (-201754588319 : Int) * (3989082129110684087876289 : Int) = (40704913907769171245761 : Int) * 1997268667233 * 1997268667233 := rfl
  have hBridge37 : (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) = N3.frac (40704913907769171245761) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082P07LogY ^ 2) = (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogY) := pow_two q11EdgeS002G028082P07LogY
  have hBridge39 : (q11EdgeS002G028082P07LogY ^ 2) = N3.frac (40704913907769171245761) (3989082129110684087876289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3989082129110684087876289 - (40704913907769171245761 : Int) * 1) * (3989082129110684087876289 : Int) = (3948377215202914916630528 : Int) * 1 * 3989082129110684087876289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2)) = N3.frac (3948377215202914916630528) (3989082129110684087876289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8047747764466051059314439394776762931228679427314705090206718011394094463152434360744924278389948197190101277468692150138750564180398763158647267035714182073313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3989082129110684087876289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7965627900973277367118541755229793022173606740748505089928343174323039766746167362600302999533202077968799990890632650071866842676923097519407990677032220491776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3948377215202914916630528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 3989082129110684087876289 * (7965627900973277367118541755229793022173606740748505089928343174323039766746167362600302999533202077968799990890632650071866842676923097519407990677032220491776 : Int) = (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 8047747764466051059314439394776762931228679427314705090206718011394094463152434360744924278389948197190101277468692150138750564180398763158647267035714182073313 * (3948377215202914916630528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))) = N3.frac (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959) (7965627900973277367118541755229793022173606740748505089928343174323039766746167362600302999533202077968799990890632650071866842676923097519407990677032220491776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7965627900973277367118541755229793022173606740748505089928343174323039766746167362600302999533202077968799990890632650071866842676923097519407990677032220491776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * (3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 : Int) = (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 1 * 7965627900973277367118541755229793022173606740748505089928343174323039766746167362600302999533202077968799990890632650071866842676923097519407990677032220491776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2)))) = N3.frac (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959) (3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((448878519729 : Int) * 1099511627776 - (897757039457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (897757039457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (897757039457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (897757039457 : Int) = (1 : Int) * 1099511627776 * (897757039457 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) / q11EdgeS002G028082P07LogDown) = N3.frac (1) (897757039457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2499322219363768681943814760753783167770607128752213042841762852942703609480244858363006312403797963769004786153086633751544814124630808 : Int) * 3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 - (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215) * (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) = (-44407201069788760124121506153179347236337006723957560120402137059113378253712125237451115633883167520465422985779551374614444669375713837624846288402640206672553 : Int) * 12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 * 3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) = N3.frac (-44407201069788760124121506153179347236337006723957560120402137059113378253712125237451115633883167520465422985779551374614444669375713837624846288402640206672553) (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44407201069788760124121506153179347236337006723957560120402137059113378253712125237451115633883167520465422985779551374614444669375713837624846288402640206672553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) * (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Int) = (10245322538024516776397402108705797161376816790127876453129215673354369920609466936323124469063173570670479667019849306484637096434109724498274034782627948114767709186670036903 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogK : Rat) * L2.lo)) = N3.frac (10245322538024516776397402108705797161376816790127876453129215673354369920609466936323124469063173570670479667019849306484637096434109724498274034782627948114767709186670036903) (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2499322219363768681943814760753783167770607128752213042841762852942703609480244858363006312403797963769004786153086633751544814124630808 : Int) * 3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 + (917707885544757087735884137371571529348214491761451205213745029365985614837499704060862031502501720776770007557203794490432667197027221226493948959 : Int) * 12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215) * (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) = (-44407201069687812256711582873528399981226133855729256526308377426539866300481866819818990666436472697000147796494106673783152251981766244233173294067725872287063 : Int) * 12328821315547169940210696064900635577478217653486319193447038072312983258739671593723721704714306403140072480457744111228260102287613215 * 3982813950486638683559270877614896511086803370374252544964171587161519883373083681300151499766601038984399995445316325035933421338461548759703995338516110245888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) = N3.frac (-44407201069687812256711582873528399981226133855729256526308377426539866300481866819818990666436472697000147796494106673783152251981766244233173294067725872287063) (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (897757039457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-44407201069687812256711582873528399981226133855729256526308377426539866300481866819818990666436472697000147796494106673783152251981766244233173294067725872287063 : Int) * 897757039457 + (1 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) * (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) = (-44407201069443809973633682011501119118745085735586435574875754111660660343741842338256191787176101623858193320859782179910143360789979916285519036455488176409943 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 * 897757039457 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) / q11EdgeS002G028082P07LogDown)) = N3.frac (-44407201069443809973633682011501119118745085735586435574875754111660660343741842338256191787176101623858193320859782179910143360789979916285519036455488176409943) (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-44407201069443809973633682011501119118745085735586435574875754111660660343741842338256191787176101623858193320859782179910143360789979916285519036455488176409943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840) * (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Int) = (10245322538057413786314363674577512062842011576832888188438450019059717153422664295073354060460705604502909361901949626523284109939590139767773202236467003695325887110217627737 : Int) * 219054767276765127595759898268819308109774185370583889973029437293883593585519602471508332487163057144141999749492397876976338173615385181783719743618386063523840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) / q11EdgeS002G028082P07LogDown)) + ((q11EdgeS002G028082P07LogK : Rat) * L2.hi)) = N3.frac (10245322538057413786314363674577512062842011576832888188438450019059717153422664295073354060460705604502909361901949626523284109939590139767773202236467003695325887110217627737) (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (539228286266 : Int) * 20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 ≤ (10245322538024516776397402108705797161376816790127876453129215673354369920609466936323124469063173570670479667019849306484637096434109724498274034782627948114767709186670036903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16130946823982320146271926129426600737545992344467998611495289980882476983110769473992645491543077315471685053263172733150463103831298168839761302752241047958161316223519817728 rfl
  have hInt115 : (10245322538024516776397402108705797161376816790127876453129215673354369920609466936323124469063173570670479667019849306484637096434109724498274034782627948114767709186670036903 : Int) * 1099511627776 < ((539228286266 : Int)+1) * 20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4759743719837596349600561727325728908543006962266457448249491255182776616582490954579850206161529422060167645014529395925191705511599740494776178900818536041838683776480182271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogK : Rat) * L2.lo))) = N3.frac (539228286266) 1099511627776 := root129_rdn_cert (539228286266 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((539228286269 : Int)-1) * 20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 < (10245322538057413786314363674577512062842011576832888188438450019059717153422664295073354060460705604502909361901949626523284109939590139767773202236467003695325887110217627737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10520210659104113038166050122513708784304570358037796662738378326487837438333023668071467324332541277305118948131097523090980775000977681618067681148180787346600594718077222911 rfl
  have hInt119 : (10245322538057413786314363674577512062842011576832888188438450019059717153422664295073354060460705604502909361901949626523284109939590139767773202236467003695325887110217627737 : Int) * 1099511627776 ≤ (539228286269 : Int) * 20890690543819916495872487856752329646088999306734456059744781236065253599693260428572495697704606737531852698277702129075654809342897909334537481653059584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10370479884715803457706437734238620861784428948696659397006402909577416161360236760501028373372065460226733750146604605984674034341920227716469800504878796653399405281922777088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) / q11EdgeS002G028082P07LogDown)) + ((q11EdgeS002G028082P07LogK : Rat) * L2.hi))) = N3.frac (539228286269) 1099511627776 := root129_rup_cert (539228286269 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082P07LogPositive.lo = N3.frac (269614143133) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G028082P07LogPositive.hi = N3.frac (539228286269) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (539228286266 : Int) * 549755813888 = (269614143133 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogK : Rat) * L2.lo))) = q11EdgeS002G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (539228286269 : Int) * 1099511627776 = (539228286269 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082P07LogY * q11EdgeS002G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P07LogY) * q11EdgeS002G028082P07LogP6) / ((1 : Rat) - (q11EdgeS002G028082P07LogY ^ 2))))) + ((q11EdgeS002G028082P07LogUp - q11EdgeS002G028082P07LogDown) / q11EdgeS002G028082P07LogDown)) + ((q11EdgeS002G028082P07LogK : Rat) * L2.hi))) = q11EdgeS002G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082P07LogValue : QI := ⟨((269614143133 : Rat) / 549755813888), ((539228286269 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P07LogValue_exact : logI q11EdgeS002G028082P07LogArgument = q11EdgeS002G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P07LogArgument q11EdgeS002G028082P07LogK q11EdgeS002G028082P07LogPositive q11EdgeS002G028082P07LogValue q11EdgeS002G028082P07LogK_exact q11EdgeS002G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07LogArgument = N3.frac (157910598691477304331795423310597695449) (96699068778874750912739719634906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96699068778874750912739719634906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96699068778874750912739719634906640624 rfl
  have hInt7 : (0 : Int) * 96699068778874750912739719634906640625 < (157910598691477304331795423310597695449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157910598691477304331795423310597695448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P07LogPositive.lo = N3.frac (269614143133) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G028082P07LogPositive.hi = N3.frac (539228286269) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082P07LogValue.lo = N3.frac (269614143133) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G028082P07LogValue.hi = N3.frac (539228286269) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (269614143133 : Int) * 549755813888 = (269614143133 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G028082P07LogPositive.lo = q11EdgeS002G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539228286269 : Int) * 1099511627776 = (539228286269 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082P07LogPositive.hi = q11EdgeS002G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P07AtanMagnitude : Rat := ((12427030366938606107 : Rat) / 1865345799218750000)
def q11EdgeS002G028082P07AtanReduced : Rat := ((1865345799218750000 : Rat) / 12427030366938606107)
def q11EdgeS002G028082P07AtanRatio : Rat := ((-4965647170063606107 : Rat) / 51573467266973174428)
def q11EdgeS002G028082P07AtanDown : Rat := ((-52932128595 : Rat) / 549755813888)
def q11EdgeS002G028082P07AtanUp : Rat := ((-105864257189 : Rat) / 1099511627776)
def q11EdgeS002G028082P07AtanIndex : Nat := 1
theorem q11EdgeS002G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P07AtanArgument = q11EdgeS002G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P07AtanArgument = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1865345799218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865345799218749999 rfl
  have hInt5 : (0 : Int) * 1865345799218750000 ≤ (12427030366938606107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12427030366938606107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P07AtanMagnitude = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hInt8 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12427030366938606107 : Int) * 1865345799218750000 = (12427030366938606107 : Int) * 1865345799218750000 := rfl
  have hBridge11 : q11EdgeS002G028082P07AtanArgument = q11EdgeS002G028082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P07AtanMagnitude = q11EdgeS002G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P07AtanMagnitude = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1865345799218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865345799218749999 rfl
  have hInt5 : (1 : Int) * 1865345799218750000 < (12427030366938606107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10561684567719856106 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1865345799218750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1865345799218750000 * (12427030366938606107 : Int) = (1865345799218750000 : Int) * 1 * (12427030366938606107 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P07AtanMagnitude) = N3.frac (1865345799218750000) (12427030366938606107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P07AtanReduced = N3.frac (1865345799218750000) (12427030366938606107) := rfl
  have hInt14 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1865345799218750000 : Int) * 12427030366938606107 = (1865345799218750000 : Int) * 12427030366938606107 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P07AtanMagnitude) = q11EdgeS002G028082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P07AtanIndex_exact : atIdx q11EdgeS002G028082P07AtanReduced = q11EdgeS002G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P07AtanReduced = N3.frac (1865345799218750000) (12427030366938606107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12427030366938606107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12427030366938606106 rfl
  have hInt12 : (1 : Int) * 12427030366938606107 ≤ (1865345799218750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2495736026811393893 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12427030366938606107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12427030366938606106 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1865345799218750000 : Int) * 8 < (3 : Int) * 12427030366938606107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22358324707065818320 rfl
  have hBridge25 : q11EdgeS002G028082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G028082P07AtanIndex]
theorem q11EdgeS002G028082P07AtanRatio_exact : (q11EdgeS002G028082P07AtanReduced - (q11EdgeS002G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P07AtanReduced * ((q11EdgeS002G028082P07AtanIndex : Rat) / 4)) = q11EdgeS002G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P07AtanReduced = N3.frac (1865345799218750000) (12427030366938606107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G028082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G028082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49708121467754424428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1865345799218750000 : Int) * 4 - (1 : Int) * 12427030366938606107) * (49708121467754424428 : Int) = (-4965647170063606107 : Int) * 12427030366938606107 * 4 := rfl
  have hBridge16 : (q11EdgeS002G028082P07AtanReduced - ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4965647170063606107) (49708121467754424428) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1865345799218750000 : Int) * (1 : Int) * (12427030366938606107 : Int) = (466336449804687500 : Int) * 12427030366938606107 * 4 := rfl
  have hBridge22 : (q11EdgeS002G028082P07AtanReduced * ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (466336449804687500) (12427030366938606107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12427030366938606107 + (466336449804687500 : Int) * 1) * (12427030366938606107 : Int) = (12893366816743293607 : Int) * 1 * 12427030366938606107 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P07AtanReduced * ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12893366816743293607) (12427030366938606107) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49708121467754424428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12427030366938606107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51573467266973174428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12893366816743293607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4965647170063606107 : Int) * 12427030366938606107 * (51573467266973174428 : Int) = (-4965647170063606107 : Int) * 49708121467754424428 * (12893366816743293607 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P07AtanReduced - ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P07AtanReduced * ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4965647170063606107) (51573467266973174428) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P07AtanRatio = N3.frac (-4965647170063606107) (51573467266973174428) := rfl
  have hInt35 : (51573467266973174428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51573467266973174428 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4965647170063606107 : Int) * 51573467266973174428 = (-4965647170063606107 : Int) * 51573467266973174428 := rfl
  have hBridge38 : ((q11EdgeS002G028082P07AtanReduced - ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P07AtanReduced * ((q11EdgeS002G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P07AtanDown_exact : rdn q11EdgeS002G028082P07AtanRatio = q11EdgeS002G028082P07AtanDown := by
  have hBridge1 : q11EdgeS002G028082P07AtanRatio = N3.frac (-4965647170063606107) (51573467266973174428) := rfl
  have hInt2 : 0 < (51573467266973174428 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105864257190 : Int) * 51573467266973174428 ≤ (-4965647170063606107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12971082312458709288 rfl
  have hInt4 : (-4965647170063606107 : Int) * 1099511627776 < ((-105864257190 : Int)+1) * 51573467266973174428 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38602384954514465139 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P07AtanRatio) = N3.frac (-105864257190) 1099511627776 := root129_rdn_cert (-105864257190 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105864257190 : Int) * 549755813888 = (-52932128595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P07AtanRatio) = q11EdgeS002G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P07AtanUp_exact : rup q11EdgeS002G028082P07AtanRatio = q11EdgeS002G028082P07AtanUp := by
  have hBridge1 : q11EdgeS002G028082P07AtanRatio = N3.frac (-4965647170063606107) (51573467266973174428) := rfl
  have hInt2 : 0 < (51573467266973174428 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105864257189 : Int)-1) * 51573467266973174428 < (-4965647170063606107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12971082312458709287 rfl
  have hInt4 : (-4965647170063606107 : Int) * 1099511627776 ≤ (-105864257189 : Int) * 51573467266973174428 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38602384954514465140 rfl
  have hBridge5 : (rup q11EdgeS002G028082P07AtanRatio) = N3.frac (-105864257189) 1099511627776 := root129_rup_cert (-105864257189 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P07AtanUp = N3.frac (-105864257189) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105864257189 : Int) * 1099511627776 = (-105864257189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P07AtanRatio) = q11EdgeS002G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P07AtanH0 : Rat := ((193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G028082P07AtanH1 : Rat := ((638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G028082P07AtanH2 : Rat := ((2111762550086368441431388739337097229545828817952839648179901915917554293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G028082P07AtanH3 : Rat := ((997592523404311872329746726298294374881153098871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G028082P07AtanH4 : Rat := ((3299329711801851680375759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P07AtanP1 : Rat := ((2801810237597616674025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082P07AtanP2 : Rat := ((7850140607506813199527419676922703109700625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082P07AtanP3 : Rat := ((21994604320693363190169462664825807479583831009729937225963765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082P07AtanP4 : Rat := ((61624707557627438204804440450698685071963758644673241904275123217646203612977125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082P07AtanP5 : Rat := ((172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082P07AtanP6 : Rat := ((483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082P07AtanH6_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 6 0 = q11EdgeS002G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P07AtanH5_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 5 1 = q11EdgeS002G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2801810237597616674025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH6)) = q11EdgeS002G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 5 0 q11EdgeS002G028082P07AtanH6 q11EdgeS002G028082P07AtanH5 q11EdgeS002G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea30ba94f63ea68b : q11EdgeS002G028082P07AtanH4 = N3.frac (3299329711801851680375759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanH4_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 4 2 = q11EdgeS002G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH4 = N3.frac (3299329711801851680375759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea30ba94f63ea68b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2801810237597616674025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2801810237597616674025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH5) = N3.frac (-2801810237597616674025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2801810237597616674025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299329711801851680375759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH5)) = N3.frac (3299329711801851680375759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299329711801851680375759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299329711801851680375759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH5)) = q11EdgeS002G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 4 1 q11EdgeS002G028082P07AtanH5 q11EdgeS002G028082P07AtanH4 q11EdgeS002G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_770eaf8185449d4b : q11EdgeS002G028082P07AtanH3 = N3.frac (997592523404311872329746726298294374881153098871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanH3_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 3 3 = q11EdgeS002G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH3 = N3.frac (997592523404311872329746726298294374881153098871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_770eaf8185449d4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH4 = N3.frac (3299329711801851680375759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ea30ba94f63ea68b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2801810237597616674025 : Int) * (3299329711801851680375759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1027121751526269133612370884878600161757217775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH4) = N3.frac (-1027121751526269133612370884878600161757217775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1027121751526269133612370884878600161757217775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (997592523404311872329746726298294374881153098871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH4)) = N3.frac (997592523404311872329746726298294374881153098871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (997592523404311872329746726298294374881153098871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (997592523404311872329746726298294374881153098871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH4)) = q11EdgeS002G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 3 2 q11EdgeS002G028082P07AtanH4 q11EdgeS002G028082P07AtanH3 q11EdgeS002G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d6aeb480ef301c6 : q11EdgeS002G028082P07AtanH2 = N3.frac (2111762550086368441431388739337097229545828817952839648179901915917554293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanH2_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 2 4 = q11EdgeS002G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH2 = N3.frac (2111762550086368441431388739337097229545828817952839648179901915917554293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6aeb480ef301c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH3 = N3.frac (997592523404311872329746726298294374881153098871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_770eaf8185449d4b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2801810237597616674025 : Int) * (997592523404311872329746726298294374881153098871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2795064945025041019703213248845321961822549095127882162031109002525775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH3) = N3.frac (-2795064945025041019703213248845321961822549095127882162031109002525775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2795064945025041019703213248845321961822549095127882162031109002525775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2111762550086368441431388739337097229545828817952839648179901915917554293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH3)) = N3.frac (2111762550086368441431388739337097229545828817952839648179901915917554293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2111762550086368441431388739337097229545828817952839648179901915917554293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2111762550086368441431388739337097229545828817952839648179901915917554293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH3)) = q11EdgeS002G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 2 3 q11EdgeS002G028082P07AtanH3 q11EdgeS002G028082P07AtanH2 q11EdgeS002G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8eee38a0a9e7eba6 : q11EdgeS002G028082P07AtanH1 = N3.frac (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanH1_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 1 5 = q11EdgeS002G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH1 = N3.frac (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8eee38a0a9e7eba6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH2 = N3.frac (2111762550086368441431388739337097229545828817952839648179901915917554293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3d6aeb480ef301c6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2801810237597616674025 : Int) * (2111762550086368441431388739337097229545828817952839648179901915917554293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-1183351586441447368973873577492030632049063154481819137797380169104628198794414288739004067865 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH2) = N3.frac (-1183351586441447368973873577492030632049063154481819137797380169104628198794414288739004067865) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-1183351586441447368973873577492030632049063154481819137797380169104628198794414288739004067865 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH2)) = N3.frac (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH2)) = q11EdgeS002G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 1 4 q11EdgeS002G028082P07AtanH2 q11EdgeS002G028082P07AtanH1 q11EdgeS002G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_922550c6cc28d23d : q11EdgeS002G028082P07AtanH0 = N3.frac (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanH0_exact : hsum (-q11EdgeS002G028082P07AtanDown ^ 2) 0 6 = q11EdgeS002G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge8 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (-2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P07AtanH0 = N3.frac (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_922550c6cc28d23d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P07AtanH1 = N3.frac (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8eee38a0a9e7eba6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2801810237597616674025 : Int) * (638914795888761893613456001826334505074197530151641508547241468095463142298575047570377053007797 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-596706005357908240695363191200849725766781145706173918272292598550971193700034704362631372831000722317196588510790975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH1) = N3.frac (-596706005357908240695363191200849725766781145706173918272292598550971193700034704362631372831000722317196588510790975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-596706005357908240695363191200849725766781145706173918272292598550971193700034704362631372831000722317196588510790975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH1)) = N3.frac (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P07AtanDown ^ 2)) * q11EdgeS002G028082P07AtanH1)) = q11EdgeS002G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P07AtanDown ^ 2) 0 5 q11EdgeS002G028082P07AtanH1 q11EdgeS002G028082P07AtanH0 q11EdgeS002G028082P07AtanH1_exact hBridge33
theorem q11EdgeS002G028082P07AtanP0_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_686ae3f1024d9f9d : q11EdgeS002G028082P07AtanP1 = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP1_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP1 = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_686ae3f1024d9f9d
  have hBridge2 : q11EdgeS002G028082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP0 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2801810237597616674025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2801810237597616674025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP0 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 0 q11EdgeS002G028082P07AtanP0 q11EdgeS002G028082P07AtanP1 q11EdgeS002G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1e103c14fb928e0d : q11EdgeS002G028082P07AtanP2 = N3.frac (7850140607506813199527419676922703109700625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP2_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP2 = N3.frac (7850140607506813199527419676922703109700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e103c14fb928e0d
  have hBridge2 : q11EdgeS002G028082P07AtanP1 = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_686ae3f1024d9f9d
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2801810237597616674025 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7850140607506813199527419676922703109700625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP1 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (7850140607506813199527419676922703109700625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7850140607506813199527419676922703109700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7850140607506813199527419676922703109700625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP1 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 1 q11EdgeS002G028082P07AtanP1 q11EdgeS002G028082P07AtanP2 q11EdgeS002G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b5f88339bfb50944 : q11EdgeS002G028082P07AtanP3 = N3.frac (21994604320693363190169462664825807479583831009729937225963765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP3_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP3 = N3.frac (21994604320693363190169462664825807479583831009729937225963765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f88339bfb50944
  have hBridge2 : q11EdgeS002G028082P07AtanP2 = N3.frac (7850140607506813199527419676922703109700625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1e103c14fb928e0d
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7850140607506813199527419676922703109700625 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (21994604320693363190169462664825807479583831009729937225963765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP2 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (21994604320693363190169462664825807479583831009729937225963765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21994604320693363190169462664825807479583831009729937225963765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (21994604320693363190169462664825807479583831009729937225963765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP2 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 2 q11EdgeS002G028082P07AtanP2 q11EdgeS002G028082P07AtanP3 q11EdgeS002G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6613a0c2b591c3d1 : q11EdgeS002G028082P07AtanP4 = N3.frac (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP4_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP4 = N3.frac (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6613a0c2b591c3d1
  have hBridge2 : q11EdgeS002G028082P07AtanP3 = N3.frac (21994604320693363190169462664825807479583831009729937225963765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b5f88339bfb50944
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21994604320693363190169462664825807479583831009729937225963765625 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP3 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP3 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 3 q11EdgeS002G028082P07AtanP3 q11EdgeS002G028082P07AtanP4 q11EdgeS002G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fd823a36e836c837 : q11EdgeS002G028082P07AtanP5 = N3.frac (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP5_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP5 = N3.frac (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd823a36e836c837
  have hBridge2 : q11EdgeS002G028082P07AtanP4 = N3.frac (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6613a0c2b591c3d1
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61624707557627438204804440450698685071963758644673241904275123217646203612977125390625 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP4 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP4 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 4 q11EdgeS002G028082P07AtanP4 q11EdgeS002G028082P07AtanP5 q11EdgeS002G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2c9a03551b38b93d : q11EdgeS002G028082P07AtanP6 = N3.frac (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanP6_exact : (q11EdgeS002G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P07AtanP6 = N3.frac (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c9a03551b38b93d
  have hBridge2 : q11EdgeS002G028082P07AtanP5 = N3.frac (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fd823a36e836c837
  have hBridge3 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-52932128595 : Int) * (-52932128595 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2801810237597616674025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P07AtanDown ^ 2) = (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanDown) := pow_two q11EdgeS002G028082P07AtanDown
  have hBridge10 : (q11EdgeS002G028082P07AtanDown ^ 2) = N3.frac (2801810237597616674025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172660736523919776562658574477860916114764860823790633903942878905384668892902476358641076832475691416015625 : Int) * (2801810237597616674025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P07AtanP5 * (q11EdgeS002G028082P07AtanDown ^ 2)) = N3.frac (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P07AtanP5 * (q11EdgeS002G028082P07AtanDown ^ 2)) = q11EdgeS002G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P07AtanDown ^ 2) 5 q11EdgeS002G028082P07AtanP5 q11EdgeS002G028082P07AtanP6 q11EdgeS002G028082P07AtanP5_exact hBridge19
def q11EdgeS002G028082P07AtanSeries : QI := ⟨((-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695 : Rat) / (1001 * 2 ^ 507)), ((-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G028082P07AtanShifted : QI := ⟨((29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533 : Rat) / (477313995361328125 * 2 ^ 507)), ((29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P07AtanPositive : QI := ⟨((284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Rat) / (477313995361328125 * 2 ^ 507)), ((284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P07AtanValue : QI := ⟨((1563290867237 : Rat) / 1099511627776), ((1563290867239 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b647f27bb13e67fd : q11EdgeS002G028082P07AtanSeries.lo = N3.frac (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8328d16219ae8dcf : q11EdgeS002G028082P07AtanSeries.hi = N3.frac (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanSeries_exact : atser q11EdgeS002G028082P07AtanRatio = q11EdgeS002G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P07AtanRatio q11EdgeS002G028082P07AtanDown q11EdgeS002G028082P07AtanUp q11EdgeS002G028082P07AtanH0 q11EdgeS002G028082P07AtanP6 q11EdgeS002G028082P07AtanSeries
    q11EdgeS002G028082P07AtanDown_exact q11EdgeS002G028082P07AtanUp_exact q11EdgeS002G028082P07AtanH0_exact q11EdgeS002G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07AtanDown = N3.frac (-52932128595) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082P07AtanUp = N3.frac (-105864257189) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P07AtanH0 = N3.frac (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_922550c6cc28d23d
  have hBridge7 : q11EdgeS002G028082P07AtanP6 = N3.frac (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2c9a03551b38b93d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-52932128595 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52932128594 rfl
  have hBridge11 : q11EdgeS002G028082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-52932128595 : Int) * (193576380530474085317415746422306879105666173979147547261376897297571945696238219188686872731241863555577866147721198273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-10246409867193708600336451682703458901374240514205880820118042004517186210857638225849370116598493195771291540466875733193927916435 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) = N3.frac (-10246409867193708600336451682703458901374240514205880820118042004517186210857638225849370116598493195771291540466875733193927916435) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G028082P07AtanDown) = N3.frac (52932128595) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-52932128595) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (52932128595 : Int) * (483762619223863160436141242633194808923653445589022152537242213006978864352008933391293309328071199668414208687654625429931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) = N3.frac (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat)) = N3.frac (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-10246409867193708600336451682703458901374240514205880820118042004517186210857638225849370116598493195771291540466875733193927916435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) - (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat))) = N3.frac (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-10246409867193708600336451682703458901374240514205880820118042004517186210857638225849370116598493195771291540466875733193927916435 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (25606585170211543900888944540643364041633277719132956098405010345547786880327598208856726902716577784164422253980100822203698763621826171875 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-40258235702112906278413515956374644706561551951854635246214604742346483402421755815867881814123023233464148851379266767089027295583599993094757143155573945 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) + (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat))) = N3.frac (-40258235702112906278413515956374644706561551951854635246214604742346483402421755815867881814123023233464148851379266767089027295583599993094757143155573945) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-105864257189 : Int) * 549755813888 - (-52932128595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G028082P07AtanUp - q11EdgeS002G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-40258235702112906278413515956374644706561551951854635246214604742346483402421755815867881814123023233464148851379266767089027295583599993094757143155573945 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) + (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P07AtanUp - q11EdgeS002G028082P07AtanDown)) = N3.frac (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G028082P07AtanSeries.lo = N3.frac (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b647f27bb13e67fd
  have hBridge53 : q11EdgeS002G028082P07AtanSeries.hi = N3.frac (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8328d16219ae8dcf
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) - (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat))) = q11EdgeS002G028082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G028082P07AtanDown * q11EdgeS002G028082P07AtanH0) + (((-q11EdgeS002G028082P07AtanDown) * q11EdgeS002G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P07AtanUp - q11EdgeS002G028082P07AtanDown)) = q11EdgeS002G028082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4916fc404a7ba11d : q11EdgeS002G028082P07AtanShifted.lo = N3.frac (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_460d638cfcd23f29 : q11EdgeS002G028082P07AtanShifted.hi = N3.frac (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanShifted_exact : atanS q11EdgeS002G028082P07AtanReduced = q11EdgeS002G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P07AtanReduced q11EdgeS002G028082P07AtanRatio q11EdgeS002G028082P07AtanIndex q11EdgeS002G028082P07AtanSeries q11EdgeS002G028082P07AtanShifted
    q11EdgeS002G028082P07AtanIndex_exact q11EdgeS002G028082P07AtanRatio_exact q11EdgeS002G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G028082P07AtanSeries.lo = N3.frac (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b647f27bb13e67fd
  have hBridge9 : q11EdgeS002G028082P07AtanSeries.hi = N3.frac (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8328d16219ae8dcf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-40258235702116849692529728534135381604020811029917046770983351217585637774014970175047452264247187169407167204358028088116140231110219362704354904386042695 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G028082P07AtanSeries.lo) = N3.frac (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-40258235701731452384508937315796888502090975844426126122580860098546432606940188785770398246527756337813934561446284985100193307605286586886875359269881017 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G028082P07AtanSeries.hi) = N3.frac (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G028082P07AtanShifted.lo = N3.frac (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4916fc404a7ba11d
  have hBridge21 : q11EdgeS002G028082P07AtanShifted.hi = N3.frac (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_460d638cfcd23f29
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G028082P07AtanSeries.lo) = q11EdgeS002G028082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G028082P07AtanSeries.hi) = q11EdgeS002G028082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G028082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef95414070cb5b69 : q11EdgeS002G028082P07AtanPositive.lo = N3.frac (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18c745a33ce22b05 : q11EdgeS002G028082P07AtanPositive.hi = N3.frac (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P07AtanPositive_exact : atanP q11EdgeS002G028082P07AtanMagnitude = q11EdgeS002G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P07AtanMagnitude q11EdgeS002G028082P07AtanReduced q11EdgeS002G028082P07AtanShifted q11EdgeS002G028082P07AtanPositive
    q11EdgeS002G028082P07AtanReduced_exact q11EdgeS002G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07AtanMagnitude = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1865345799218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865345799218749999 rfl
  have hInt7 : (1 : Int) * 1865345799218750000 < (12427030366938606107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10561684567719856106 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P07AtanShifted.lo = N3.frac (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4916fc404a7ba11d
  have hBridge24 : q11EdgeS002G028082P07AtanShifted.hi = N3.frac (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_460d638cfcd23f29
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29797076382425992869931681287838054568246299735232752125124277351715634090121697997998827502307455958506014859368915385645400941415315235499856218234760435263596706413811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P07AtanShifted.hi) = N3.frac (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (29797076382242221112395929371927559366672005108786422103860716606862606375502723454379720790037240392667487225849356479704961458901541885082710716902675738836120893899533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P07AtanShifted.lo) = N3.frac (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P07AtanPositive.lo = N3.frac (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef95414070cb5b69
  have hBridge46 : q11EdgeS002G028082P07AtanPositive.hi = N3.frac (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18c745a33ce22b05
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P07AtanShifted.hi) = q11EdgeS002G028082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P07AtanShifted.lo) = q11EdgeS002G028082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P07AtanValue_exact : atanI q11EdgeS002G028082P07AtanArgument = q11EdgeS002G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P07AtanArgument q11EdgeS002G028082P07AtanMagnitude q11EdgeS002G028082P07AtanPositive q11EdgeS002G028082P07AtanValue
    q11EdgeS002G028082P07AtanMagnitude_exact q11EdgeS002G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07AtanArgument = N3.frac (12427030366938606107) (1865345799218750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1865345799218750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1865345799218749999 rfl
  have hInt7 : (0 : Int) * 1865345799218750000 ≤ (12427030366938606107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12427030366938606107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P07AtanPositive.lo = N3.frac (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef95414070cb5b69
  have hBridge10 : q11EdgeS002G028082P07AtanPositive.hi = N3.frac (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18c745a33ce22b05
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1563290867237 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 157071529057256337594725973386369244577632784280106479448833132908157450173751871644739756823545300149260631911740358475152966108638004047252170981847172440225656428560384 rfl
  have hInt13 : (284349149996432743701967307262853656273352995158592206613588048042606972710343547941245502300479644620469094000193979232548897228340165659236251800138380625710319848112909 : Int) * 1099511627776 < ((1563290867237 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42920170070187388716504671543100161633845407131582232359807898553282364901997593042647533363114249491122520603621435414021013005279920662610002853416827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P07AtanPositive.lo) = N3.frac (1563290867237) 1099511627776 := root129_rdn_cert (1563290867237 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1563290867239 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159139015296669588108873032613590992870044710527084892198351412198084794791709738553593449102367319263463433525632633341976586075030435724500635724077771359772639003410431 rfl
  have hInt17 : (284349149996616515460503017674401370106483443009685883665908999744518443984005727642171808088128607509744558084646835886691252473430747979099267197040054945687106529803507 : Int) * 1099511627776 ≤ (1563290867239 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40852683830774138202357612315878413341433480884603819610289619263355020284039726133793841084292230376919718989729160547197393038887488985361538111186228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G028082P07AtanPositive.hi) = N3.frac (1563290867239) 1099511627776 := root129_rup_cert (1563290867239 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P07AtanValue.lo = N3.frac (1563290867237) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082P07AtanValue.hi = N3.frac (1563290867239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1563290867237 : Int) * 1099511627776 = (1563290867237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P07AtanPositive.lo) = q11EdgeS002G028082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1563290867239 : Int) * 1099511627776 = (1563290867239 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P07AtanPositive.hi) = q11EdgeS002G028082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P07 : EV := ⟨⟨((-376113880551 : Rat) / 549755813888), ((-752227761099 : Rat) / 1099511627776)⟩, ⟨((269614143133 : Rat) / 1099511627776), ((539228286269 : Rat) / 2199023255552)⟩, ⟨((1563290867237 : Rat) / 1099511627776), ((1563290867239 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082P07AtU_exact : edge q11EdgeS002G028082P07U q11EdgeS002G028082Y = q11EdgeS002G028082P07 := by
  refine q11Edge082_exact q11EdgeS002G028082P07U q11EdgeS002G028082Y q11EdgeS002G028082P07LogArgument q11EdgeS002G028082P07AtanArgument q11EdgeS002G028082P07LogValue q11EdgeS002G028082P07AtanValue q11EdgeS002G028082P07
    q11EdgeS002G028082P07LogArgument_exact q11EdgeS002G028082P07AtanArgument_exact q11EdgeS002G028082P07LogValue_exact q11EdgeS002G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P07U = N3.frac (12427030366938606107) (9833568466171105625) := rfl
  have hBridge5 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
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
  have hInt17 : 0 < (9833568466171105625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9833568466171105624 rfl
  have hInt18 : (0 : Int) * 9833568466171105625 ≤ (12427030366938606107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12427030366938606107 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P07LogValue.lo = N3.frac (269614143133) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G028082P07LogValue.hi = N3.frac (539228286269) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (269614143133 : Int) * (1099511627776 : Int) = (269614143133 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) = N3.frac (269614143133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (539228286269 : Int) * (2199023255552 : Int) = (539228286269 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) = N3.frac (539228286269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P07AtanValue.lo = N3.frac (1563290867237) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082P07AtanValue.hi = N3.frac (1563290867239) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((269614143133 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829897484643 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-829897484643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12427030366938606107 : Int) * (-829897484643 : Int) * (10812122871086535935881379840000 : Int) = (-10313161243104526516607858514801 : Int) * 9833568466171105625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10313161243104526516607858514801) (10812122871086535935881379840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1563290867237 : Int) * (1081212287108653593588137984 : Int) = (291607805215757456457109375 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.lo) = N3.frac (291607805215757456457109375) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10812122871086535935881379840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10313161243104526516607858514801 : Int) * 1081212287108653593588137984 + (291607805215757456457109375 : Int) * 10812122871086535935881379840000) * (10812122871086535935881379840000 : Int) = (-7397083190946951952036764764801 : Int) * 10812122871086535935881379840000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.lo)) = N3.frac (-7397083190946951952036764764801) (10812122871086535935881379840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((539228286269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1659794969283 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1659794969283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9833568466171105625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12427030366938606107 : Int) * (-1659794969283 : Int) * (21624245742173071871762759680000 : Int) = (-20626322486171771942114901211281 : Int) * 9833568466171105625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20626322486171771942114901211281) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1563290867239 : Int) * (1081212287108653593588137984 : Int) = (291607805216130525616953125 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.hi) = N3.frac (291607805216130525616953125) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21624245742173071871762759680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20626322486171771942114901211281 : Int) * 1081212287108653593588137984 + (291607805216130525616953125 : Int) * 21624245742173071871762759680000) * (21624245742173071871762759680000 : Int) = (-14794166381849161429775838711281 : Int) * 21624245742173071871762759680000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.hi)) = N3.frac (-14794166381849161429775838711281) (21624245742173071871762759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10812122871086535935881379840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-752227761102 : Int) * 10812122871086535935881379840000 ≤ (-7397083190946951952036764764801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4581729495312678950489684967424 rfl
  have hInt80 : (-7397083190946951952036764764801 : Int) * 1099511627776 < ((-752227761102 : Int)+1) * 10812122871086535935881379840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6230393375773856985391694872575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.lo))) = N3.frac (-752227761102) 1099511627776 := root129_rdn_cert (-752227761102 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21624245742173071871762759680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-752227761099 : Int)-1) * 21624245742173071871762759680000 < (-14794166381849161429775838711281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15109838252059088207546043858943 rfl
  have hInt84 : (-14794166381849161429775838711281 : Int) * 1099511627776 ≤ (-752227761099 : Int) * 21624245742173071871762759680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6514407490113983664216715821056 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.hi))) = N3.frac (-752227761099) 1099511627776 := root129_rup_cert (-752227761099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P07.g.lo = N3.frac (-376113880551) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-752227761102 : Int) * 549755813888 = (-376113880551 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.lo))) = q11EdgeS002G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P07.g.hi = N3.frac (-752227761099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-752227761099 : Int) * 1099511627776 = (-752227761099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P07AtanValue.hi))) = q11EdgeS002G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P07.l.lo = N3.frac (269614143133) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (269614143133 : Int) * 1099511627776 = (269614143133 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.lo) = q11EdgeS002G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P07.l.hi = N3.frac (539228286269) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (539228286269 : Int) * 2199023255552 = (539228286269 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P07LogValue.hi) = q11EdgeS002G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P07.a.lo = N3.frac (1563290867237) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1563290867237 : Int) * 1099511627776 = (1563290867237 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082P07AtanValue.lo = q11EdgeS002G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P07.a.hi = N3.frac (1563290867239) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1563290867239 : Int) * 1099511627776 = (1563290867239 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082P07AtanValue.hi = q11EdgeS002G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P07_exact : edge (q11EdgeS002G028082X - pinnedEdge 7) q11EdgeS002G028082Y = q11EdgeS002G028082P07 := by
  rw [q11EdgeS002G028082P07U_exact]
  exact q11EdgeS002G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
