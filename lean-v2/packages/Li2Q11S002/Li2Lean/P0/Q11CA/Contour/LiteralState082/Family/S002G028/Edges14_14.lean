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
def q11EdgeS002G028082E0U : Rat := ((187918359131048799481 : Rat) / 78668547729368845000)
def q11EdgeS002G028082E0LogArgument : Rat := ((35535998655348266091991993703411345869361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082E0AtanArgument : Rat := ((187918359131048799481 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082E0U_exact : q11EdgeS002G028082X = q11EdgeS002G028082E0U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082E0U = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187918359131048799481 : Int) * 78668547729368845000 = (187918359131048799481 : Int) * 78668547729368845000 := rfl
  have hBridge6 : q11EdgeS002G028082X = q11EdgeS002G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G028082E0LogArgument_exact : q11EdgeS002G028082E0U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082E0LogArgument := by
  have hBridge1 : q11EdgeS002G028082E0U = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187918359131048799481 : Int) * (187918359131048799481 : Int) * (6188740401847984058415342056634025000000 : Int) = (35313309698505831711952931203411345869361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082E0U * q11EdgeS002G028082E0U) = N3.frac (35313309698505831711952931203411345869361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0U ^ 2) = (q11EdgeS002G028082E0U * q11EdgeS002G028082E0U) := pow_two q11EdgeS002G028082E0U
  have hBridge8 : (q11EdgeS002G028082E0U ^ 2) = N3.frac (35313309698505831711952931203411345869361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt10 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2984553278750000 : Int) * (2984553278750000 : Int) * (247549616073919362336613682265361 : Int) = (8907558273697375201562500000000 : Int) * 15733709545873769 * 15733709545873769 := rfl
  have hBridge14 : (q11EdgeS002G028082Y * q11EdgeS002G028082Y) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G028082Y ^ 2) = (q11EdgeS002G028082Y * q11EdgeS002G028082Y) := pow_two q11EdgeS002G028082Y
  have hBridge16 : (q11EdgeS002G028082Y ^ 2) = N3.frac (8907558273697375201562500000000) (247549616073919362336613682265361) := hBridge15.trans hBridge14
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247549616073919362336613682265361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35313309698505831711952931203411345869361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082E0U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082E0LogArgument = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 = (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082E0U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082E0AtanArgument_exact : q11EdgeS002G028082E0U / q11EdgeS002G028082Y = q11EdgeS002G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G028082E0U = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187918359131048799481 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (187918359131048799481 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082E0U / q11EdgeS002G028082Y) = N3.frac (187918359131048799481) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082E0AtanArgument = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187918359131048799481 : Int) * 14922766393750000000 = (187918359131048799481 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082E0U / q11EdgeS002G028082Y) = q11EdgeS002G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082E0LogK : Int := 3
def q11EdgeS002G028082E0LogDown : Rat := ((394590025485 : Rat) / 549755813888)
def q11EdgeS002G028082E0LogUp : Rat := ((789180050971 : Rat) / 1099511627776)
def q11EdgeS002G028082E0LogY : Rat := ((-155165788403 : Rat) / 944345839373)
theorem q11EdgeS002G028082E0LogK_exact : logRed q11EdgeS002G028082E0LogArgument = q11EdgeS002G028082E0LogK := by
  have hBridge1 : q11EdgeS002G028082E0LogArgument = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2409605020383998929289904140049267355759 : Int) * 35535998655348266091991993703411345869361 + (13836049858985427420354550003195768113981 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082E0LogArgument.num = (35535998655348266091991993703411345869361 : Int) ∧ q11EdgeS002G028082E0LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (-2409605020383998929289904140049267355759) (13836049858985427420354550003195768113981) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35535998655348266091991993703411345869361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35535998655348266091991993703411345869361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35535998655348266091991993703411345869361 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35535998655348266091991993703411345869361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082E0LogArgument / pow2z (2 : Int)) = N3.frac (35535998655348266091991993703411345869361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24754961607391936233661368226536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24754961607391936233661368226536099999999 rfl
  have hInt41 : (4 : Int) * 24754961607391936233661368226536100000000 < (35535998655348266091991993703411345869361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7588149536477053341330508204089637608082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35535998655348266091991993703411345869361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G028082E0LogDown_exact : rdn (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK) = q11EdgeS002G028082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogArgument = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49509923214783872467322736453072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35535998655348266091991993703411345869361 : Int) * 1 * (49509923214783872467322736453072200000000 : Int) = (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK) = N3.frac (35535998655348266091991993703411345869361) (49509923214783872467322736453072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49509923214783872467322736453072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789180050970 : Int) * 49509923214783872467322736453072200000000 ≤ (35535998655348266091991993703411345869361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23796527689566341721955651838012954971136 rfl
  have hInt18 : (35535998655348266091991993703411345869361 : Int) * 1099511627776 < ((789180050970 : Int)+1) * 49509923214783872467322736453072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25713395525217530745367084615059245028863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK)) = N3.frac (789180050970) 1099511627776 := root129_rdn_cert (789180050970 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082E0LogDown = N3.frac (394590025485) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789180050970 : Int) * 549755813888 = (394590025485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK)) = q11EdgeS002G028082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082E0LogUp_exact : rup (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK) = q11EdgeS002G028082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogArgument = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49509923214783872467322736453072200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35535998655348266091991993703411345869361 : Int) * 1 * (49509923214783872467322736453072200000000 : Int) = (35535998655348266091991993703411345869361 : Int) * 6188740401847984058415342056634025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK) = N3.frac (35535998655348266091991993703411345869361) (49509923214783872467322736453072200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49509923214783872467322736453072200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789180050971 : Int)-1) * 49509923214783872467322736453072200000000 < (35535998655348266091991993703411345869361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23796527689566341721955651838012954971135 rfl
  have hInt18 : (35535998655348266091991993703411345869361 : Int) * 1099511627776 ≤ (789180050971 : Int) * 49509923214783872467322736453072200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25713395525217530745367084615059245028864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK)) = N3.frac (789180050971) 1099511627776 := root129_rup_cert (789180050971 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082E0LogUp = N3.frac (789180050971) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789180050971 : Int) * 1099511627776 = (789180050971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082E0LogArgument / pow2z q11EdgeS002G028082E0LogK)) = q11EdgeS002G028082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082E0LogY_exact : logCoordinate q11EdgeS002G028082E0LogDown = q11EdgeS002G028082E0LogY := by
  have hBridge1 : q11EdgeS002G028082E0LogDown = N3.frac (394590025485) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((394590025485 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-155165788403 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082E0LogDown - (1 : Rat)) = N3.frac (-155165788403) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((394590025485 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (944345839373 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082E0LogDown + (1 : Rat)) = N3.frac (944345839373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-155165788403 : Int) * 549755813888 * (944345839373 : Int) = (-155165788403 : Int) * 549755813888 * (944345839373 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082E0LogDown - (1 : Rat)) / (q11EdgeS002G028082E0LogDown + (1 : Rat))) = N3.frac (-155165788403) (944345839373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082E0LogDown = ((q11EdgeS002G028082E0LogDown - (1 : Rat)) / (q11EdgeS002G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082E0LogDown = N3.frac (-155165788403) (944345839373) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt23 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-155165788403 : Int) * 944345839373 = (-155165788403 : Int) * 944345839373 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082E0LogDown = q11EdgeS002G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082E0LogH0 : Rat := ((1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372 : Rat) / 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785)
def q11EdgeS002G028082E0LogH1 : Rat := ((742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043 : Rat) / 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665)
def q11EdgeS002G028082E0LogH2 : Rat := ((501177155386603830486304334682332908407398436627161089763593504072539329632 : Rat) / 2457478156954050725189829215370928436612957992709610214158023770345693712385)
def q11EdgeS002G028082E0LogH3 : Rat := ((80423279171092181394996112939876049483248542833759 : Rat) / 551134400547908548107709406570493973032890686734213)
def q11EdgeS002G028082E0LogH4 : Rat := ((10026367504768576210978100 : Rat) / 88287117369768495786279771)
def q11EdgeS002G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082E0LogP1 : Rat := ((24076421890724569290409 : Rat) / 891789064341095917033129)
def q11EdgeS002G028082E0LogP2 : Rat := ((579674091060161243949375029962623801779387281 : Rat) / 795287735278367313286737960419183222269683530641)
def q11EdgeS002G028082E0LogP3 : Rat := ((13956477975486733525580306106269042993175302324903085603756969887929 : Rat) / 709228905325844365134149845705895652702152378848372356178361838483605689)
def q11EdgeS002G028082E0LogP4 : Rat := ((336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961 : Rat) / 632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881)
def q11EdgeS002G028082E0LogP5 : Rat := ((8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049 : Rat) / 564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649)
def q11EdgeS002G028082E0LogP6 : Rat := ((194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041 : Rat) / 503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721)
theorem q11EdgeS002G028082E0LogH6_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 6 0 = q11EdgeS002G028082E0LogH6 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082E0LogH5_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 5 1 = q11EdgeS002G028082E0LogH5 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 891789064341095917033129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH6)) = q11EdgeS002G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 5 0 q11EdgeS002G028082E0LogH6 q11EdgeS002G028082E0LogH5 q11EdgeS002G028082E0LogH6_exact hBridge32
theorem q11EdgeS002G028082E0LogH4_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 4 2 = q11EdgeS002G028082E0LogH4 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH4 = N3.frac (10026367504768576210978100) (88287117369768495786279771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9809679707752055087364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (1 : Int) * (9809679707752055087364419 : Int) = (24076421890724569290409 : Int) * 891789064341095917033129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH5) = N3.frac (24076421890724569290409) (9809679707752055087364419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9809679707752055087364419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88287117369768495786279771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9809679707752055087364419 + (24076421890724569290409 : Int) * 9) * (88287117369768495786279771 : Int) = (10026367504768576210978100 : Int) * 9 * 9809679707752055087364419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH5)) = N3.frac (10026367504768576210978100) (88287117369768495786279771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88287117369768495786279771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88287117369768495786279771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10026367504768576210978100 : Int) * 88287117369768495786279771 = (10026367504768576210978100 : Int) * 88287117369768495786279771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH5)) = q11EdgeS002G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 4 1 q11EdgeS002G028082E0LogH5 q11EdgeS002G028082E0LogH4 q11EdgeS002G028082E0LogH5_exact hBridge32
theorem q11EdgeS002G028082E0LogH3_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 3 3 = q11EdgeS002G028082E0LogH3 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH3 = N3.frac (80423279171092181394996112939876049483248542833759) (551134400547908548107709406570493973032890686734213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH4 = N3.frac (10026367504768576210978100) (88287117369768495786279771) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88287117369768495786279771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78733485792558364015387058081499139004698669533459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (10026367504768576210978100 : Int) * (78733485792558364015387058081499139004698669533459 : Int) = (241399054076259625658436408339558639792839042900 : Int) * 891789064341095917033129 * 88287117369768495786279771 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH4) = N3.frac (241399054076259625658436408339558639792839042900) (78733485792558364015387058081499139004698669533459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78733485792558364015387058081499139004698669533459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (551134400547908548107709406570493973032890686734213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78733485792558364015387058081499139004698669533459 + (241399054076259625658436408339558639792839042900 : Int) * 7) * (551134400547908548107709406570493973032890686734213 : Int) = (80423279171092181394996112939876049483248542833759 : Int) * 7 * 78733485792558364015387058081499139004698669533459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH4)) = N3.frac (80423279171092181394996112939876049483248542833759) (551134400547908548107709406570493973032890686734213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (551134400547908548107709406570493973032890686734213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (551134400547908548107709406570493973032890686734213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80423279171092181394996112939876049483248542833759 : Int) * 551134400547908548107709406570493973032890686734213 = (80423279171092181394996112939876049483248542833759 : Int) * 551134400547908548107709406570493973032890686734213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH4)) = q11EdgeS002G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 3 2 q11EdgeS002G028082E0LogH4 q11EdgeS002G028082E0LogH3 q11EdgeS002G028082E0LogH4_exact hBridge32
theorem q11EdgeS002G028082E0LogH2_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 2 4 = q11EdgeS002G028082E0LogH2 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH2 = N3.frac (501177155386603830486304334682332908407398436627161089763593504072539329632) (2457478156954050725189829215370928436612957992709610214158023770345693712385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH3 = N3.frac (80423279171092181394996112939876049483248542833759) (551134400547908548107709406570493973032890686734213) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (551134400547908548107709406570493973032890686734213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (491495631390810145037965843074185687322591598541922042831604754069138742477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (80423279171092181394996112939876049483248542833759 : Int) * (491495631390810145037965843074185687322591598541922042831604754069138742477 : Int) = (1936304799158737089667698321629444216961367617047809386397750000680117431 : Int) * 891789064341095917033129 * 551134400547908548107709406570493973032890686734213 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH3) = N3.frac (1936304799158737089667698321629444216961367617047809386397750000680117431) (491495631390810145037965843074185687322591598541922042831604754069138742477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (491495631390810145037965843074185687322591598541922042831604754069138742477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2457478156954050725189829215370928436612957992709610214158023770345693712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 491495631390810145037965843074185687322591598541922042831604754069138742477 + (1936304799158737089667698321629444216961367617047809386397750000680117431 : Int) * 5) * (2457478156954050725189829215370928436612957992709610214158023770345693712385 : Int) = (501177155386603830486304334682332908407398436627161089763593504072539329632 : Int) * 5 * 491495631390810145037965843074185687322591598541922042831604754069138742477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH3)) = N3.frac (501177155386603830486304334682332908407398436627161089763593504072539329632) (2457478156954050725189829215370928436612957992709610214158023770345693712385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2457478156954050725189829215370928436612957992709610214158023770345693712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2457478156954050725189829215370928436612957992709610214158023770345693712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501177155386603830486304334682332908407398436627161089763593504072539329632 : Int) * 2457478156954050725189829215370928436612957992709610214158023770345693712385 = (501177155386603830486304334682332908407398436627161089763593504072539329632 : Int) * 2457478156954050725189829215370928436612957992709610214158023770345693712385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH3)) = q11EdgeS002G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 2 3 q11EdgeS002G028082E0LogH3 q11EdgeS002G028082E0LogH2 q11EdgeS002G028082E0LogH3_exact hBridge32
theorem q11EdgeS002G028082E0LogH1_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 1 5 = q11EdgeS002G028082E0LogH1 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH1 = N3.frac (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043) (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH2 = N3.frac (501177155386603830486304334682332908407398436627161089763593504072539329632) (2457478156954050725189829215370928436612957992709610214158023770345693712385) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2457478156954050725189829215370928436612957992709610214158023770345693712385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (501177155386603830486304334682332908407398436627161089763593504072539329632 : Int) * (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) = (12066552635081097452925979698267469085420851561435416905653115632620032162645572118214202787099488 : Int) * 891789064341095917033129 * 2457478156954050725189829215370928436612957992709610214158023770345693712385 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH2) = N3.frac (12066552635081097452925979698267469085420851561435416905653115632620032162645572118214202787099488) (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 + (12066552635081097452925979698267469085420851561435416905653115632620032162645572118214202787099488 : Int) * 3) * (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) = (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043 : Int) * 3 * 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH2)) = N3.frac (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043) (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043 : Int) * 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 = (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043 : Int) * 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH2)) = q11EdgeS002G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 1 4 q11EdgeS002G028082E0LogH2 q11EdgeS002G028082E0LogH1 q11EdgeS002G028082E0LogH2_exact hBridge32
theorem q11EdgeS002G028082E0LogH0_exact : hsum (q11EdgeS002G028082E0LogY ^ 2) 0 6 = q11EdgeS002G028082E0LogH0 := by
  have hBridge1 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt2 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge6 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge8 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E0LogH0 = N3.frac (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372) (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E0LogH1 = N3.frac (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043) (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665) := rfl
  have hInt19 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (24076421890724569290409 : Int) * (742583934711325681706487536741722544106488958526008378729365803065157142108381349103173642467967043 : Int) * (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) = (17878764101384145988600157518070355803940713471786487173574696528282503621525584813664930002278051972536698017859307990587 : Int) * 891789064341095917033129 * 2191552146228733752760684671130365225063204320893718885471138062297611329837207330954878319042602665 := rfl
  have hBridge23 : ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH1) = N3.frac (17878764101384145988600157518070355803940713471786487173574696528282503621525584813664930002278051972536698017859307990587) (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 + (17878764101384145988600157518070355803940713471786487173574696528282503621525584813664930002278051972536698017859307990587 : Int) * 1) * (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) = (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372 : Int) * 1 * 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH1)) = N3.frac (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372) (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372 : Int) * 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 = (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372 : Int) * 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082E0LogY ^ 2) * q11EdgeS002G028082E0LogH1)) = q11EdgeS002G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 0 5 q11EdgeS002G028082E0LogH1 q11EdgeS002G028082E0LogH0 q11EdgeS002G028082E0LogH1_exact hBridge32
theorem q11EdgeS002G028082E0LogP0_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082E0LogP0 := by
  have hBridge1 : q11EdgeS002G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082E0LogP1_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082E0LogP1 := by
  have hBridge1 : q11EdgeS002G028082E0LogP1 = N3.frac (24076421890724569290409) (891789064341095917033129) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (24076421890724569290409 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 1 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP0 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24076421890724569290409 : Int) * 891789064341095917033129 = (24076421890724569290409 : Int) * 891789064341095917033129 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP0 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 0 q11EdgeS002G028082E0LogP0 q11EdgeS002G028082E0LogP1 q11EdgeS002G028082E0LogP0_exact hBridge19
theorem q11EdgeS002G028082E0LogP2_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082E0LogP2 := by
  have hBridge1 : q11EdgeS002G028082E0LogP2 = N3.frac (579674091060161243949375029962623801779387281) (795287735278367313286737960419183222269683530641) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP1 = N3.frac (24076421890724569290409) (891789064341095917033129) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795287735278367313286737960419183222269683530641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24076421890724569290409 : Int) * (24076421890724569290409 : Int) * (795287735278367313286737960419183222269683530641 : Int) = (579674091060161243949375029962623801779387281 : Int) * 891789064341095917033129 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP1 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (579674091060161243949375029962623801779387281) (795287735278367313286737960419183222269683530641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (795287735278367313286737960419183222269683530641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (795287735278367313286737960419183222269683530641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (579674091060161243949375029962623801779387281 : Int) * 795287735278367313286737960419183222269683530641 = (579674091060161243949375029962623801779387281 : Int) * 795287735278367313286737960419183222269683530641 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP1 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 1 q11EdgeS002G028082E0LogP1 q11EdgeS002G028082E0LogP2 q11EdgeS002G028082E0LogP1_exact hBridge19
theorem q11EdgeS002G028082E0LogP3_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082E0LogP3 := by
  have hBridge1 : q11EdgeS002G028082E0LogP3 = N3.frac (13956477975486733525580306106269042993175302324903085603756969887929) (709228905325844365134149845705895652702152378848372356178361838483605689) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP2 = N3.frac (579674091060161243949375029962623801779387281) (795287735278367313286737960419183222269683530641) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (795287735278367313286737960419183222269683530641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (709228905325844365134149845705895652702152378848372356178361838483605689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (579674091060161243949375029962623801779387281 : Int) * (24076421890724569290409 : Int) * (709228905325844365134149845705895652702152378848372356178361838483605689 : Int) = (13956477975486733525580306106269042993175302324903085603756969887929 : Int) * 795287735278367313286737960419183222269683530641 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP2 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (13956477975486733525580306106269042993175302324903085603756969887929) (709228905325844365134149845705895652702152378848372356178361838483605689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (709228905325844365134149845705895652702152378848372356178361838483605689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (709228905325844365134149845705895652702152378848372356178361838483605689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13956477975486733525580306106269042993175302324903085603756969887929 : Int) * 709228905325844365134149845705895652702152378848372356178361838483605689 = (13956477975486733525580306106269042993175302324903085603756969887929 : Int) * 709228905325844365134149845705895652702152378848372356178361838483605689 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP2 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 2 q11EdgeS002G028082E0LogP2 q11EdgeS002G028082E0LogP3 q11EdgeS002G028082E0LogP2_exact hBridge19
theorem q11EdgeS002G028082E0LogP4_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082E0LogP4 := by
  have hBridge1 : q11EdgeS002G028082E0LogP4 = N3.frac (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961) (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP3 = N3.frac (13956477975486733525580306106269042993175302324903085603756969887929) (709228905325844365134149845705895652702152378848372356178361838483605689) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (709228905325844365134149845705895652702152378848372356178361838483605689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13956477975486733525580306106269042993175302324903085603756969887929 : Int) * (24076421890724569290409 : Int) * (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 : Int) = (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961 : Int) * 709228905325844365134149845705895652702152378848372356178361838483605689 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP3 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961) (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961 : Int) * 632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 = (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961 : Int) * 632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP3 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 3 q11EdgeS002G028082E0LogP3 q11EdgeS002G028082E0LogP4 q11EdgeS002G028082E0LogP3_exact hBridge19
theorem q11EdgeS002G028082E0LogP5_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082E0LogP5 := by
  have hBridge1 : q11EdgeS002G028082E0LogP5 = N3.frac (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049) (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP4 = N3.frac (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961) (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (336022051846424109803185816296899646195601339730673084594137252755413393381994695784572961 : Int) * (24076421890724569290409 : Int) * (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 : Int) = (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049 : Int) * 632482581884194445241178837267060671013911780921708192055162499941590571381589417302995185870881 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP4 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049) (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049 : Int) * 564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 = (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049 : Int) * 564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP4 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 4 q11EdgeS002G028082E0LogP4 q11EdgeS002G028082E0LogP5 q11EdgeS002G028082E0LogP4_exact hBridge19
theorem q11EdgeS002G028082E0LogP6_exact : (q11EdgeS002G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082E0LogP6 := by
  have hBridge1 : q11EdgeS002G028082E0LogP6 = N3.frac (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041) (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721) := rfl
  have hBridge2 : q11EdgeS002G028082E0LogP5 = N3.frac (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049) (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649) := rfl
  have hBridge3 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hInt4 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge8 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge10 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge9.trans hBridge8
  have hInt11 : (564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8090208684841431615157326304712357228358849322315534177501811453981227099411980787927829835924146143880858031049 : Int) * (24076421890724569290409 : Int) * (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 : Int) = (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041 : Int) * 564041049910546346990900537104088013269705165260689217514618646556434148519797574133465634456060477422428525805593416649 * 891789064341095917033129 := rfl
  have hBridge15 : (q11EdgeS002G028082E0LogP5 * (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041) (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041 : Int) * 503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 = (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041 : Int) * 503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 := rfl
  have hBridge19 : (q11EdgeS002G028082E0LogP5 * (q11EdgeS002G028082E0LogY ^ 2)) = q11EdgeS002G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0LogY ^ 2) 5 q11EdgeS002G028082E0LogP5 q11EdgeS002G028082E0LogP6 q11EdgeS002G028082E0LogP5_exact hBridge19
def q11EdgeS002G028082E0LogPositive : QI := ⟨((1921742533513 : Rat) / 1099511627776), ((1921742533803 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082E0LogPositive_exact : logPos q11EdgeS002G028082E0LogArgument q11EdgeS002G028082E0LogK = q11EdgeS002G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082E0LogArgument q11EdgeS002G028082E0LogK q11EdgeS002G028082E0LogDown q11EdgeS002G028082E0LogUp q11EdgeS002G028082E0LogY q11EdgeS002G028082E0LogH0 q11EdgeS002G028082E0LogP6 q11EdgeS002G028082E0LogPositive
    q11EdgeS002G028082E0LogDown_exact q11EdgeS002G028082E0LogUp_exact q11EdgeS002G028082E0LogY_exact q11EdgeS002G028082E0LogH0_exact q11EdgeS002G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0LogDown = N3.frac (394590025485) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082E0LogUp = N3.frac (789180050971) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082E0LogY = N3.frac (-155165788403) (944345839373) := rfl
  have hBridge7 : q11EdgeS002G028082E0LogH0 = N3.frac (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372) (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785) := rfl
  have hBridge8 : q11EdgeS002G028082E0LogP6 = N3.frac (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041) (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (394590025485 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394590025484 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (944345839373 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944345839372 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-155165788403 : Int) * 1 < (0 : Int) * 944345839373 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155165788402 rfl
  have hBridge16 : q11EdgeS002G028082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082E0LogY) = N3.frac (155165788403) (944345839373) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-155165788403) (944345839373))
  have hInt18 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-155165788403 : Int) * (1972281002041427238312070518583735321783469111100074625861728306846326828242624179186123353392527606241251539934240496679372 : Int) * (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) = (-306030536634016909900051388967378354177210884676240677953970325995992604868877147733045573006361730751366138615334265442265059886922916 : Int) * 944345839373 * 1954402237940043092323470361065664965979528397628288138688153610318044324621098594372458423390249554268714841916381188688785 := rfl
  have hBridge22 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0) = N3.frac (-306030536634016909900051388967378354177210884676240677953970325995992604868877147733045573006361730751366138615334265442265059886922916) (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-306030536634016909900051388967378354177210884676240677953970325995992604868877147733045573006361730751366138615334265442265059886922916 : Int) * (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) = (-612061073268033819800102777934756708354421769352481355907940651991985209737754295466091146012723461502732277230668530884530119773845832 : Int) * 1 * 1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) = N3.frac (-612061073268033819800102777934756708354421769352481355907940651991985209737754295466091146012723461502732277230668530884530119773845832) (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (475011283456517395454596822210487238043334012750010782039576358978447672639929167775906882448843169903164183131580294390335170960522571743008191337516359933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155165788403 : Int) * (194783277480246272084148192056727650415861831388815085983333675933076618762867106648153070222501228975811037318951410183605242819909041 : Int) * (475011283456517395454596822210487238043334012750010782039576358978447672639929167775906882448843169903164183131580294390335170960522571743008191337516359933 : Int) = (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 944345839373 * 503005640149695509675201096641499819216182918112454936738097564249591913725614863387196582337478637094184995392825880931118411348467226433164721 := rfl
  have hBridge32 : ((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) = N3.frac (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523) (475011283456517395454596822210487238043334012750010782039576358978447672639929167775906882448843169903164183131580294390335170960522571743008191337516359933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (944345839373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-155165788403 : Int) * (-155165788403 : Int) * (891789064341095917033129 : Int) = (24076421890724569290409 : Int) * 944345839373 * 944345839373 := rfl
  have hBridge37 : (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) = N3.frac (24076421890724569290409) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082E0LogY ^ 2) = (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogY) := pow_two q11EdgeS002G028082E0LogY
  have hBridge39 : (q11EdgeS002G028082E0LogY ^ 2) = N3.frac (24076421890724569290409) (891789064341095917033129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 891789064341095917033129 - (24076421890724569290409 : Int) * 1) * (891789064341095917033129 : Int) = (867712642450371347742720 : Int) * 1 * 891789064341095917033129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2)) = N3.frac (867712642450371347742720) (891789064341095917033129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (475011283456517395454596822210487238043334012750010782039576358978447672639929167775906882448843169903164183131580294390335170960522571743008191337516359933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (891789064341095917033129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (462186981701030346889397352914689574518993614068613309125096001509608658486642502030472358300145284847986270362856218110811915464221669166743108307061309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (867712642450371347742720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 891789064341095917033129 * (462186981701030346889397352914689574518993614068613309125096001509608658486642502030472358300145284847986270362856218110811915464221669166743108307061309440 : Int) = (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 475011283456517395454596822210487238043334012750010782039576358978447672639929167775906882448843169903164183131580294390335170960522571743008191337516359933 * (867712642450371347742720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))) = N3.frac (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523) (462186981701030346889397352914689574518993614068613309125096001509608658486642502030472358300145284847986270362856218110811915464221669166743108307061309440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (462186981701030346889397352914689574518993614068613309125096001509608658486642502030472358300145284847986270362856218110811915464221669166743108307061309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * (231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 : Int) = (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 1 * 462186981701030346889397352914689574518993614068613309125096001509608658486642502030472358300145284847986270362856218110811915464221669166743108307061309440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2)))) = N3.frac (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523) (231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G028082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G028082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((789180050971 : Int) * 549755813888 - (394590025485 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789180050970 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (394590025485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (789180050970 : Int) = (1 : Int) * 1099511627776 * (394590025485 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) / q11EdgeS002G028082E0LogDown) = N3.frac (1) (789180050970) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-612061073268033819800102777934756708354421769352481355907940651991985209737754295466091146012723461502732277230668530884530119773845832 : Int) * 231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 - (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805) * (5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480 : Int) = (-1967011597910615618744526972655483401755303663831565666097234537428508064320853576748169265293337478751012207116697214704487081639208826014879427543663538509 : Int) * 1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 * 231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) = N3.frac (-1967011597910615618744526972655483401755303663831565666097234537428508064320853576748169265293337478751012207116697214704487081639208826014879427543663538509) (5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1967011597910615618744526972655483401755303663831565666097234537428508064320853576748169265293337478751012207116697214704487081639208826014879427543663538509 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480) * (565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000 : Int) = (988672936201689040297950233538622882789783119272184746760591549774381792072307773616954211436671586988178961928505168887840990119250346173556565912060258463462537352966723 : Int) * 5931399598496556118413932695738516206327084713880537467105398686039977783911912109391061931518531155549157136323321465755419581790844754306536556607286804480 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogK : Rat) * L2.lo)) = N3.frac (988672936201689040297950233538622882789783119272184746760591549774381792072307773616954211436671586988178961928505168887840990119250346173556565912060258463462537352966723) (565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-612061073268033819800102777934756708354421769352481355907940651991985209737754295466091146012723461502732277230668530884530119773845832 : Int) * 231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 + (30223700817942728066538504179169207977026971884160945252584204344375940215745737103776153864899425824668147821944350934387750487075441291512651523 : Int) * 1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805) * (3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688 : Int) = (-1180206957815479386054080159143904112334770592606508665626183608677511344785733187403932856379696948211705008870239375906806240204382580607004064747608456197 : Int) * 1845631621859959660467998150948842761068337233792975464778564256227353921222130242288049704030009431669828632583507997510938164096531805 * 231093490850515173444698676457344787259496807034306654562548000754804329243321251015236179150072642423993135181428109055405957732110834583371554153530654720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) = N3.frac (-1180206957815479386054080159143904112334770592606508665626183608677511344785733187403932856379696948211705008870239375906806240204382580607004064747608456197) (3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789180050970 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1180206957815479386054080159143904112334770592606508665626183608677511344785733187403932856379696948211705008870239375906806240204382580607004064747608456197 : Int) * 789180050970 + (1 : Int) * 3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688) * (17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440 : Int) = (-5901034789054849225505666316263977618063787182331146420212013337522299953475813174190106494187680176605742481047108813694043810904184394399790782790134443033 : Int) * 3558839759097933671048359617443109723796250828328322480263239211623986670347147265634637158911118693329494281793992879453251749074506852583921933964372082688 * 789180050970 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) / q11EdgeS002G028082E0LogDown)) = N3.frac (-5901034789054849225505666316263977618063787182331146420212013337522299953475813174190106494187680176605742481047108813694043810904184394399790782790134443033) (17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5901034789054849225505666316263977618063787182331146420212013337522299953475813174190106494187680176605742481047108813694043810904184394399790782790134443033 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440) * (1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000 : Int) = (2966018809051100372730751144464377635058711807789202596141210115821343797379594995982542274292957291466075515096757573125025031080135679866327644902335043205286944964618551 : Int) * 17794198795489668355241798087215548618981254141641612401316196058119933351735736328173185794555593466647471408969964397266258745372534262919609669821860413440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) / q11EdgeS002G028082E0LogDown)) + ((q11EdgeS002G028082E0LogK : Rat) * L2.hi)) = N3.frac (2966018809051100372730751144464377635058711807789202596141210115821343797379594995982542274292957291466075515096757573125025031080135679866327644902335043205286944964618551) (1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921742533513 : Int) * 565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000 ≤ (988672936201689040297950233538622882789783119272184746760591549774381792072307773616954211436671586988178961928505168887840990119250346173556565912060258463462537352966723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 423701464698874064458258670785354127945970784690947560807301685567955957178859247256961200657667808242701938896619633659309868525958053302545329247951066155643868490498048 rfl
  have hInt115 : (988672936201689040297950233538622882789783119272184746760591549774381792072307773616954211436671586988178961928505168887840990119250346173556565912060258463462537352966723 : Int) * 1099511627776 < ((1921742533513 : Int)+1) * 565662345742850887147324819158412571556766959560445543966808193782804277793112955988985245849469295077243531830150744033376653842052913122800498638848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141960881043976822689066148373058443610796174869497983159506508214848320614253708732024045191801486834541592933531110374066785316094859820255169390896933844356131509501951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogK : Rat) * L2.lo))) = N3.frac (1921742533513) 1099511627776 := root129_rdn_cert (1921742533513 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921742533803 : Int)-1) * 1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000 < (2966018809051100372730751144464377635058711807789202596141210115821343797379594995982542274292957291466075515096757573125025031080135679866327644902335043205286944964618551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260597404457852114975159707397587477198918843824553281059261671014899037989385001923470036490392579305593951401271046887902170864319040808489006952049387209869736936472575 rfl
  have hInt119 : (2966018809051100372730751144464377635058711807789202596141210115821343797379594995982542274292957291466075515096757573125025031080135679866327644902335043205286944964618551 : Int) * 1099511627776 ≤ (1921742533803 : Int) * 1696987037228552661441974457475237714670300878681336631900424581348412833379338867966955737548407885231730595490452232100129961526158739368401495916544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436389632770700546466814750077650237471382034856783350841162910333513795389953866043485701058015305926136644089181185212227790661839698559912488964494612790130263063527424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) / q11EdgeS002G028082E0LogDown)) + ((q11EdgeS002G028082E0LogK : Rat) * L2.hi))) = N3.frac (1921742533803) 1099511627776 := root129_rup_cert (1921742533803 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082E0LogPositive.lo = N3.frac (1921742533513) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G028082E0LogPositive.hi = N3.frac (1921742533803) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921742533513 : Int) * 1099511627776 = (1921742533513 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogK : Rat) * L2.lo))) = q11EdgeS002G028082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921742533803 : Int) * 1099511627776 = (1921742533803 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082E0LogY * q11EdgeS002G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E0LogY) * q11EdgeS002G028082E0LogP6) / ((1 : Rat) - (q11EdgeS002G028082E0LogY ^ 2))))) + ((q11EdgeS002G028082E0LogUp - q11EdgeS002G028082E0LogDown) / q11EdgeS002G028082E0LogDown)) + ((q11EdgeS002G028082E0LogK : Rat) * L2.hi))) = q11EdgeS002G028082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082E0LogValue : QI := ⟨((1921742533513 : Rat) / 1099511627776), ((1921742533803 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082E0LogValue_exact : logI q11EdgeS002G028082E0LogArgument = q11EdgeS002G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082E0LogArgument q11EdgeS002G028082E0LogK q11EdgeS002G028082E0LogPositive q11EdgeS002G028082E0LogValue q11EdgeS002G028082E0LogK_exact q11EdgeS002G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0LogArgument = N3.frac (35535998655348266091991993703411345869361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (35535998655348266091991993703411345869361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35535998655348266091991993703411345869360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082E0LogPositive.lo = N3.frac (1921742533513) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082E0LogPositive.hi = N3.frac (1921742533803) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082E0LogValue.lo = N3.frac (1921742533513) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082E0LogValue.hi = N3.frac (1921742533803) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1921742533513 : Int) * 1099511627776 = (1921742533513 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082E0LogPositive.lo = q11EdgeS002G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1921742533803 : Int) * 1099511627776 = (1921742533803 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082E0LogPositive.hi = q11EdgeS002G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082E0AtanMagnitude : Rat := ((187918359131048799481 : Rat) / 14922766393750000000)
def q11EdgeS002G028082E0AtanReduced : Rat := ((14922766393750000000 : Rat) / 187918359131048799481)
def q11EdgeS002G028082E0AtanRatio : Rat := ((14922766393750000000 : Rat) / 187918359131048799481)
def q11EdgeS002G028082E0AtanDown : Rat := ((87313210079 : Rat) / 1099511627776)
def q11EdgeS002G028082E0AtanUp : Rat := ((2728537815 : Rat) / 34359738368)
def q11EdgeS002G028082E0AtanIndex : Nat := 0
theorem q11EdgeS002G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082E0AtanArgument = q11EdgeS002G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082E0AtanArgument = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (187918359131048799481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187918359131048799481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082E0AtanMagnitude = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187918359131048799481 : Int) * 14922766393750000000 = (187918359131048799481 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082E0AtanArgument = q11EdgeS002G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082E0AtanMagnitude = q11EdgeS002G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G028082E0AtanMagnitude = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (187918359131048799481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172995592737298799480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (187918359131048799481 : Int) = (14922766393750000000 : Int) * 1 * (187918359131048799481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082E0AtanMagnitude) = N3.frac (14922766393750000000) (187918359131048799481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082E0AtanReduced = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hInt14 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 187918359131048799481 = (14922766393750000000 : Int) * 187918359131048799481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082E0AtanMagnitude) = q11EdgeS002G028082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082E0AtanIndex_exact : atIdx q11EdgeS002G028082E0AtanReduced = q11EdgeS002G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G028082E0AtanReduced = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187918359131048799481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187918359131048799480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 187918359131048799481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68536227981048799480 rfl
  have hBridge13 : q11EdgeS002G028082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082E0AtanIndex]
theorem q11EdgeS002G028082E0AtanRatio_exact : (q11EdgeS002G028082E0AtanReduced - (q11EdgeS002G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082E0AtanReduced * ((q11EdgeS002G028082E0AtanIndex : Rat) / 4)) = q11EdgeS002G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G028082E0AtanReduced = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 187918359131048799481) * (187918359131048799481 : Int) = (14922766393750000000 : Int) * 187918359131048799481 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082E0AtanReduced - ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (187918359131048799481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187918359131048799481 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082E0AtanReduced * ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082E0AtanReduced * ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (187918359131048799481 : Int) = (14922766393750000000 : Int) * 187918359131048799481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082E0AtanReduced - ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082E0AtanReduced * ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (187918359131048799481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082E0AtanRatio = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hInt35 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187918359131048799481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 187918359131048799481 = (14922766393750000000 : Int) * 187918359131048799481 := rfl
  have hBridge38 : ((q11EdgeS002G028082E0AtanReduced - ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082E0AtanReduced * ((q11EdgeS002G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082E0AtanDown_exact : rdn q11EdgeS002G028082E0AtanRatio = q11EdgeS002G028082E0AtanDown := by
  have hBridge1 : q11EdgeS002G028082E0AtanRatio = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hInt2 : 0 < (187918359131048799481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87313210079 : Int) * 187918359131048799481 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2820132114700831001 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((87313210079 : Int)+1) * 187918359131048799481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185098227016347968479 rfl
  have hBridge5 : (rdn q11EdgeS002G028082E0AtanRatio) = N3.frac (87313210079) 1099511627776 := root129_rdn_cert (87313210079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87313210079 : Int) * 1099511627776 = (87313210079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082E0AtanRatio) = q11EdgeS002G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082E0AtanUp_exact : rup q11EdgeS002G028082E0AtanRatio = q11EdgeS002G028082E0AtanUp := by
  have hBridge1 : q11EdgeS002G028082E0AtanRatio = N3.frac (14922766393750000000) (187918359131048799481) := rfl
  have hInt2 : 0 < (187918359131048799481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87313210080 : Int)-1) * 187918359131048799481 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2820132114700831000 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (87313210080 : Int) * 187918359131048799481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185098227016347968480 rfl
  have hBridge5 : (rup q11EdgeS002G028082E0AtanRatio) = N3.frac (87313210080) 1099511627776 := root129_rup_cert (87313210080 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082E0AtanUp = N3.frac (2728537815) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87313210080 : Int) * 34359738368 = (2728537815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082E0AtanRatio) = q11EdgeS002G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082E0AtanH0 : Rat := ((8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G028082E0AtanH1 : Rat := ((2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G028082E0AtanH2 : Rat := ((1218936687126307370443198143238092114973083732507246596442031401953450972293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G028082E0AtanH3 : Rat := ((143982663668798371678568790299138295821079464309695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G028082E0AtanH4 : Rat := ((13229571645872224637091767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082E0AtanP1 : Rat := ((7623596654299587186241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G028082E0AtanP2 : Rat := ((58119225947447859457306077357387799619710081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G028082E0AtanP3 : Rat := ((443077536483445256566281688745519540346653137803600247010972195521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G028082E0AtanP4 : Rat := ((3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G028082E0AtanP5 : Rat := ((25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G028082E0AtanP6 : Rat := ((196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G028082E0AtanH6_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 6 0 = q11EdgeS002G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082E0AtanH5_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 5 1 = q11EdgeS002G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7623596654299587186241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH6)) = q11EdgeS002G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 5 0 q11EdgeS002G028082E0AtanH6 q11EdgeS002G028082E0AtanH5 q11EdgeS002G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1da7c06f44902d20 : q11EdgeS002G028082E0AtanH4 = N3.frac (13229571645872224637091767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanH4_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 4 2 = q11EdgeS002G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH4 = N3.frac (13229571645872224637091767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1da7c06f44902d20
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7623596654299587186241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7623596654299587186241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH5) = N3.frac (-7623596654299587186241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7623596654299587186241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229571645872224637091767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH5)) = N3.frac (13229571645872224637091767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229571645872224637091767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229571645872224637091767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH5)) = q11EdgeS002G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 4 1 q11EdgeS002G028082E0AtanH5 q11EdgeS002G028082E0AtanH4 q11EdgeS002G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a67b90d97d1e0d3 : q11EdgeS002G028082E0AtanH3 = N3.frac (143982663668798371678568790299138295821079464309695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanH3_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 3 3 = q11EdgeS002G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH3 = N3.frac (143982663668798371678568790299138295821079464309695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a67b90d97d1e0d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH4 = N3.frac (13229571645872224637091767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1da7c06f44902d20
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7623596654299587186241 : Int) * (13229571645872224637091767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-100856918137288174799429734253389017836836777847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH4) = N3.frac (-100856918137288174799429734253389017836836777847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-100856918137288174799429734253389017836836777847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143982663668798371678568790299138295821079464309695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH4)) = N3.frac (143982663668798371678568790299138295821079464309695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143982663668798371678568790299138295821079464309695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143982663668798371678568790299138295821079464309695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH4)) = q11EdgeS002G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 3 2 q11EdgeS002G028082E0AtanH4 q11EdgeS002G028082E0AtanH3 q11EdgeS002G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3f1040bb54f901f : q11EdgeS002G028082E0AtanH2 = N3.frac (1218936687126307370443198143238092114973083732507246596442031401953450972293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanH2_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 2 4 = q11EdgeS002G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH2 = N3.frac (1218936687126307370443198143238092114973083732507246596442031401953450972293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3f1040bb54f901f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH3 = N3.frac (143982663668798371678568790299138295821079464309695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a67b90d97d1e0d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7623596654299587186241 : Int) * (143982663668798371678568790299138295821079464309695 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1097665753022593991605404955350083299072521605511468307248339108466906495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH3) = N3.frac (-1097665753022593991605404955350083299072521605511468307248339108466906495) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1097665753022593991605404955350083299072521605511468307248339108466906495 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218936687126307370443198143238092114973083732507246596442031401953450972293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH3)) = N3.frac (1218936687126307370443198143238092114973083732507246596442031401953450972293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218936687126307370443198143238092114973083732507246596442031401953450972293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218936687126307370443198143238092114973083732507246596442031401953450972293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH3)) = q11EdgeS002G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 2 3 q11EdgeS002G028082E0AtanH3 q11EdgeS002G028082E0AtanH2 q11EdgeS002G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab571e66e246f7b3 : q11EdgeS002G028082E0AtanH1 = N3.frac (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanH1_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 1 5 = q11EdgeS002G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH1 = N3.frac (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab571e66e246f7b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH2 = N3.frac (1218936687126307370443198143238092114973083732507246596442031401953450972293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c3f1040bb54f901f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7623596654299587186241 : Int) * (1218936687126307370443198143238092114973083732507246596442031401953450972293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9292681649779139556988400455128509153902520140458031004261094812865650125703360355271005521820613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH2) = N3.frac (-9292681649779139556988400455128509153902520140458031004261094812865650125703360355271005521820613) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9292681649779139556988400455128509153902520140458031004261094812865650125703360355271005521820613 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH2)) = N3.frac (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH2)) = q11EdgeS002G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 1 4 q11EdgeS002G028082E0AtanH2 q11EdgeS002G028082E0AtanH1 q11EdgeS002G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_267683c7ac365971 : q11EdgeS002G028082E0AtanH0 = N3.frac (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanH0_exact : hsum (-q11EdgeS002G028082E0AtanDown ^ 2) 0 6 = q11EdgeS002G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge8 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (-7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E0AtanH0 = N3.frac (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_267683c7ac365971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E0AtanH1 = N3.frac (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab571e66e246f7b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7623596654299587186241 : Int) * (2457772344838872005609261670170704183212221203181475918284571962221798133150936474921250204889924667 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18737065025143675892308258922804655092616426004880271464640658158668691211436034440642393697371436740594181488116988906747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH1) = N3.frac (-18737065025143675892308258922804655092616426004880271464640658158668691211436034440642393697371436740594181488116988906747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18737065025143675892308258922804655092616426004880271464640658158668691211436034440642393697371436740594181488116988906747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH1)) = N3.frac (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082E0AtanDown ^ 2)) * q11EdgeS002G028082E0AtanH1)) = q11EdgeS002G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E0AtanDown ^ 2) 0 5 q11EdgeS002G028082E0AtanH1 q11EdgeS002G028082E0AtanH0 q11EdgeS002G028082E0AtanH1_exact hBridge33
theorem q11EdgeS002G028082E0AtanP0_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cce087649d60b5df : q11EdgeS002G028082E0AtanP1 = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP1_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP1 = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cce087649d60b5df
  have hBridge2 : q11EdgeS002G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP0 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7623596654299587186241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7623596654299587186241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP0 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 0 q11EdgeS002G028082E0AtanP0 q11EdgeS002G028082E0AtanP1 q11EdgeS002G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_443f0c96a62ef8c8 : q11EdgeS002G028082E0AtanP2 = N3.frac (58119225947447859457306077357387799619710081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP2_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP2 = N3.frac (58119225947447859457306077357387799619710081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_443f0c96a62ef8c8
  have hBridge2 : q11EdgeS002G028082E0AtanP1 = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cce087649d60b5df
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7623596654299587186241 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58119225947447859457306077357387799619710081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP1 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (58119225947447859457306077357387799619710081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58119225947447859457306077357387799619710081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58119225947447859457306077357387799619710081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP1 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 1 q11EdgeS002G028082E0AtanP1 q11EdgeS002G028082E0AtanP2 q11EdgeS002G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_79103e8a8a05ce1b : q11EdgeS002G028082E0AtanP3 = N3.frac (443077536483445256566281688745519540346653137803600247010972195521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP3_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP3 = N3.frac (443077536483445256566281688745519540346653137803600247010972195521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79103e8a8a05ce1b
  have hBridge2 : q11EdgeS002G028082E0AtanP2 = N3.frac (58119225947447859457306077357387799619710081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_443f0c96a62ef8c8
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58119225947447859457306077357387799619710081 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (443077536483445256566281688745519540346653137803600247010972195521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP2 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (443077536483445256566281688745519540346653137803600247010972195521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (443077536483445256566281688745519540346653137803600247010972195521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (443077536483445256566281688745519540346653137803600247010972195521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP2 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 2 q11EdgeS002G028082E0AtanP2 q11EdgeS002G028082E0AtanP3 q11EdgeS002G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f94b9d1d8fcb29f7 : q11EdgeS002G028082E0AtanP4 = N3.frac (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP4_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP4 = N3.frac (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f94b9d1d8fcb29f7
  have hBridge2 : q11EdgeS002G028082E0AtanP3 = N3.frac (443077536483445256566281688745519540346653137803600247010972195521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_79103e8a8a05ce1b
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (443077536483445256566281688745519540346653137803600247010972195521 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP3 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP3 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 3 q11EdgeS002G028082E0AtanP3 q11EdgeS002G028082E0AtanP4 q11EdgeS002G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_40748ff906808af0 : q11EdgeS002G028082E0AtanP5 = N3.frac (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP5_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP5 = N3.frac (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40748ff906808af0
  have hBridge2 : q11EdgeS002G028082E0AtanP4 = N3.frac (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f94b9d1d8fcb29f7
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3377844424730496536792545997834062885725434817646265239562615355942519117444022493026561 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP4 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP4 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 4 q11EdgeS002G028082E0AtanP4 q11EdgeS002G028082E0AtanP5 q11EdgeS002G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d4661d85cb957927 : q11EdgeS002G028082E0AtanP6 = N3.frac (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanP6_exact : (q11EdgeS002G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G028082E0AtanP6 = N3.frac (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4661d85cb957927
  have hBridge2 : q11EdgeS002G028082E0AtanP5 = N3.frac (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40748ff906808af0
  have hBridge3 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87313210079 : Int) * (87313210079 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7623596654299587186241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E0AtanDown ^ 2) = (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanDown) := pow_two q11EdgeS002G028082E0AtanDown
  have hBridge10 : (q11EdgeS002G028082E0AtanDown ^ 2) = N3.frac (7623596654299587186241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25751323455119927156415100333429327049475681818862699577030960388635337488099080891066434091237435454066747201 : Int) * (7623596654299587186241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E0AtanP5 * (q11EdgeS002G028082E0AtanDown ^ 2)) = N3.frac (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E0AtanP5 * (q11EdgeS002G028082E0AtanDown ^ 2)) = q11EdgeS002G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E0AtanDown ^ 2) 5 q11EdgeS002G028082E0AtanP5 q11EdgeS002G028082E0AtanP6 q11EdgeS002G028082E0AtanP5_exact hBridge19
def q11EdgeS002G028082E0AtanSeries : QI := ⟨((12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Rat) / (45045 * 2 ^ 520)), ((12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G028082E0AtanShifted : QI := ⟨((12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Rat) / (45045 * 2 ^ 520)), ((12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G028082E0AtanPositive : QI := ⟨((4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G028082E0AtanValue : QI := ⟨((409994614951 : Rat) / 274877906944), ((819989229903 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_95ff346050b9090c : q11EdgeS002G028082E0AtanSeries.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a11c2f732e95ac34 : q11EdgeS002G028082E0AtanSeries.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanSeries_exact : atser q11EdgeS002G028082E0AtanRatio = q11EdgeS002G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082E0AtanRatio q11EdgeS002G028082E0AtanDown q11EdgeS002G028082E0AtanUp q11EdgeS002G028082E0AtanH0 q11EdgeS002G028082E0AtanP6 q11EdgeS002G028082E0AtanSeries
    q11EdgeS002G028082E0AtanDown_exact q11EdgeS002G028082E0AtanUp_exact q11EdgeS002G028082E0AtanH0_exact q11EdgeS002G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0AtanDown = N3.frac (87313210079) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082E0AtanUp = N3.frac (2728537815) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G028082E0AtanH0 = N3.frac (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_267683c7ac365971
  have hBridge7 : q11EdgeS002G028082E0AtanP6 = N3.frac (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d4661d85cb957927
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87313210079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87313210079 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87313210079 : Int) * (8928758762545994587265451672067631489459814146148379200493594012254675319076918704951078755418306149184810309397453075641093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (779598589578890502297905279982062924535160426770949441838051234485728966584499359245398156789512424326110857140184808300995430714176347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) = N3.frac (779598589578890502297905279982062924535160426770949441838051234485728966584499359245398156789512424326110857140184808300995430714176347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87313210079 : Int) * (196317703336238762374271138759005386241350293369632880691328522078198904756206106493490433897642087670359525815736176448551052461441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) = N3.frac (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat)) = N3.frac (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((779598589578890502297905279982062924535160426770949441838051234485728966584499359245398156789512424326110857140184808300995430714176347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) - ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat))) = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((779598589578890502297905279982062924535160426770949441838051234485728966584499359245398156789512424326110857140184808300995430714176347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17141128873623814232887696762971596641983554361611036510907910001818370636926336055288776300881686383514236979008196618292550178722348080063839 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12252199230401957737129801681301433044173351047134221318160778082616680493324550583294274956649452687069235164670902530983890828697208579259709219786597883450071 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) + ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat))) = N3.frac (12252199230401957737129801681301433044173351047134221318160778082616680493324550583294274956649452687069235164670902530983890828697208579259709219786597883450071) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2728537815 : Int) * 1099511627776 - (87313210079 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G028082E0AtanUp - q11EdgeS002G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12252199230401957737129801681301433044173351047134221318160778082616680493324550583294274956649452687069235164670902530983890828697208579259709219786597883450071 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) + ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G028082E0AtanUp - q11EdgeS002G028082E0AtanDown)) = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082E0AtanSeries.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ff346050b9090c
  have hBridge52 : q11EdgeS002G028082E0AtanSeries.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a11c2f732e95ac34
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) - ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat))) = q11EdgeS002G028082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanH0) + ((q11EdgeS002G028082E0AtanDown * q11EdgeS002G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G028082E0AtanUp - q11EdgeS002G028082E0AtanDown)) = q11EdgeS002G028082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7832dbca57aa346 : q11EdgeS002G028082E0AtanShifted.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24645359e44e49bb : q11EdgeS002G028082E0AtanShifted.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanShifted_exact : atanS q11EdgeS002G028082E0AtanReduced = q11EdgeS002G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082E0AtanReduced q11EdgeS002G028082E0AtanRatio q11EdgeS002G028082E0AtanIndex q11EdgeS002G028082E0AtanSeries q11EdgeS002G028082E0AtanShifted
    q11EdgeS002G028082E0AtanIndex_exact q11EdgeS002G028082E0AtanRatio_exact q11EdgeS002G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0AtanSeries.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95ff346050b9090c
  have hBridge5 : q11EdgeS002G028082E0AtanSeries.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a11c2f732e95ac34
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082E0AtanSeries.lo) = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082E0AtanSeries.hi) = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082E0AtanShifted.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7832dbca57aa346
  have hBridge17 : q11EdgeS002G028082E0AtanShifted.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24645359e44e49bb
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082E0AtanSeries.lo) = q11EdgeS002G028082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082E0AtanSeries.hi) = q11EdgeS002G028082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17c3500a9d50a187 : q11EdgeS002G028082E0AtanPositive.lo = N3.frac (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ce3ebbb8ffcdf27 : q11EdgeS002G028082E0AtanPositive.hi = N3.frac (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E0AtanPositive_exact : atanP q11EdgeS002G028082E0AtanMagnitude = q11EdgeS002G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082E0AtanMagnitude q11EdgeS002G028082E0AtanReduced q11EdgeS002G028082E0AtanShifted q11EdgeS002G028082E0AtanPositive
    q11EdgeS002G028082E0AtanReduced_exact q11EdgeS002G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0AtanMagnitude = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (187918359131048799481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172995592737298799480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082E0AtanShifted.lo = N3.frac (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7832dbca57aa346
  have hBridge24 : q11EdgeS002G028082E0AtanShifted.hi = N3.frac (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24645359e44e49bb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12252199230542576900578785551364017091389384223376666921497121708107131218570875453269411299007771875481730160511796935096254590025534033324182760598219724427991 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082E0AtanShifted.hi) = N3.frac (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (12252199230401838949106707468268799132434783653969492372129052118133659901508237981985761057140589535849470054584264777321626301894643811886970673914403041045801 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082E0AtanShifted.lo) = N3.frac (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082E0AtanPositive.lo = N3.frac (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17c3500a9d50a187
  have hBridge46 : q11EdgeS002G028082E0AtanPositive.hi = N3.frac (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce3ebbb8ffcdf27
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082E0AtanShifted.hi) = q11EdgeS002G028082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082E0AtanShifted.lo) = q11EdgeS002G028082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082E0AtanValue_exact : atanI q11EdgeS002G028082E0AtanArgument = q11EdgeS002G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082E0AtanArgument q11EdgeS002G028082E0AtanMagnitude q11EdgeS002G028082E0AtanPositive q11EdgeS002G028082E0AtanValue
    q11EdgeS002G028082E0AtanMagnitude_exact q11EdgeS002G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0AtanArgument = N3.frac (187918359131048799481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (187918359131048799481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187918359131048799481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082E0AtanPositive.lo = N3.frac (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17c3500a9d50a187
  have hBridge10 : q11EdgeS002G028082E0AtanPositive.hi = N3.frac (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce3ebbb8ffcdf27
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1639978459804 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1842633953063083731812844908125052990386677343426889958574355829977026016270497175630707398768130323209593996135685279852521514501654544814061718000210950080112748749737951232 rfl
  have hInt13 : (4398582441178881900555697821959721821448192314141047884028249181778402916566713366462474910796085337052215695084828398287711153188200118702160066365514024968604992521868655557 : Int) * 1099511627776 < ((1639978459804 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1106363645590550478882037689746931085845295475853307110271141363540780920910474130863630627408276731967639817594833588119682311920533605787681952505057888319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G028082E0AtanPositive.lo) = N3.frac (1639978459804) 1099511627776 := root129_rdn_cert (1639978459804 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1639978459806 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1845125134677450232326850125924710413785857956332992192762098610706544842328040495166594841318153741137700472644394042542000482420381721901292557737518425785878453218101428223 rfl
  have hInt17 : (4398582441181566263963693810988589089924354268508565888313066379057586481658381905272845970664088245411779748686313082446932975335521120891089004021104745601797693723516093499 : Int) * 1099511627776 ≤ (1639978459806 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1103872463976183978368032471947273662446114862947204876083398582811262094852930811327743184858253314039533341086124825430203344001806428700451112767750412614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G028082E0AtanPositive.hi) = N3.frac (1639978459806) 1099511627776 := root129_rup_cert (1639978459806 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082E0AtanValue.lo = N3.frac (409994614951) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G028082E0AtanValue.hi = N3.frac (819989229903) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639978459804 : Int) * 274877906944 = (409994614951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082E0AtanPositive.lo) = q11EdgeS002G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639978459806 : Int) * 549755813888 = (819989229903 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082E0AtanPositive.hi) = q11EdgeS002G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082E0 : EV := ⟨⟨((-20084948195 : Rat) / 1099511627776), ((-20084947847 : Rat) / 1099511627776)⟩, ⟨((1921742533513 : Rat) / 2199023255552), ((1921742533803 : Rat) / 2199023255552)⟩, ⟨((409994614951 : Rat) / 274877906944), ((819989229903 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082E0AtU_exact : edge q11EdgeS002G028082E0U q11EdgeS002G028082Y = q11EdgeS002G028082E0 := by
  refine q11Edge082_exact q11EdgeS002G028082E0U q11EdgeS002G028082Y q11EdgeS002G028082E0LogArgument q11EdgeS002G028082E0AtanArgument q11EdgeS002G028082E0LogValue q11EdgeS002G028082E0AtanValue q11EdgeS002G028082E0
    q11EdgeS002G028082E0LogArgument_exact q11EdgeS002G028082E0AtanArgument_exact q11EdgeS002G028082E0LogValue_exact q11EdgeS002G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E0U = N3.frac (187918359131048799481) (78668547729368845000) := rfl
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
  have hInt17 : 0 < (78668547729368845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78668547729368844999 rfl
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (187918359131048799481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187918359131048799481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082E0LogValue.lo = N3.frac (1921742533513) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082E0LogValue.hi = N3.frac (1921742533803) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1921742533513 : Int) * (2199023255552 : Int) = (1921742533513 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) = N3.frac (1921742533513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1921742533803 : Int) * (2199023255552 : Int) = (1921742533803 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) = N3.frac (1921742533803) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082E0AtanValue.lo = N3.frac (409994614951) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G028082E0AtanValue.hi = N3.frac (819989229903) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1921742533513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277280722039 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-277280722039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187918359131048799481 : Int) * (-277280722039 : Int) * (172993965937384574974102077440000 : Int) = (-52106138304241319743435808461759 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-52106138304241319743435808461759) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (409994614951 : Int) * (270303071777163398397034496 : Int) = (76478173270115676286953125 : Int) * 15733709545873769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.lo) = N3.frac (76478173270115676286953125) (270303071777163398397034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52106138304241319743435808461759 : Int) * 270303071777163398397034496 + (76478173270115676286953125 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-3160107411367286919785808461759 : Int) * 172993965937384574974102077440000 * 270303071777163398397034496 := rfl
  have hBridge57 : ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.lo)) = N3.frac (-3160107411367286919785808461759) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1921742533803 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-277280721749 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-277280721749) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187918359131048799481 : Int) * (-277280721749 : Int) * (172993965937384574974102077440000 : Int) = (-52106138249744995595431656612269 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-52106138249744995595431656612269) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (819989229903 : Int) * (540606143554326796794068992 : Int) = (152956346540417887153828125 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.hi) = N3.frac (152956346540417887153828125) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52106138249744995595431656612269 : Int) * 540606143554326796794068992 + (152956346540417887153828125 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-3160107356811271706206656612269 : Int) * 172993965937384574974102077440000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.hi)) = N3.frac (-3160107356811271706206656612269) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-20084948195 : Int) * 172993965937384574974102077440000 ≤ (-3160107411367286919785808461759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80516515176406288971485482582016 rfl
  have hInt80 : (-3160107411367286919785808461759 : Int) * 1099511627776 < ((-20084948195 : Int)+1) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92477450760978286002616594857983 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.lo))) = N3.frac (-20084948195) 1099511627776 := root129_rdn_cert (-20084948195 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-20084947847 : Int)-1) * 172993965937384574974102077440000 < (-3160107356811271706206656612269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36583427358592322008295466336255 rfl
  have hInt84 : (-3160107356811271706206656612269 : Int) * 1099511627776 ≤ (-20084947847 : Int) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136410538578792252965806611103744 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.hi))) = N3.frac (-20084947847) 1099511627776 := root129_rup_cert (-20084947847 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082E0.g.lo = N3.frac (-20084948195) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-20084948195 : Int) * 1099511627776 = (-20084948195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.lo))) = q11EdgeS002G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082E0.g.hi = N3.frac (-20084947847) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-20084947847 : Int) * 1099511627776 = (-20084947847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E0AtanValue.hi))) = q11EdgeS002G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082E0.l.lo = N3.frac (1921742533513) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1921742533513 : Int) * 2199023255552 = (1921742533513 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.lo) = q11EdgeS002G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082E0.l.hi = N3.frac (1921742533803) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1921742533803 : Int) * 2199023255552 = (1921742533803 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E0LogValue.hi) = q11EdgeS002G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082E0.a.lo = N3.frac (409994614951) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (409994614951 : Int) * 274877906944 = (409994614951 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G028082E0AtanValue.lo = q11EdgeS002G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082E0.a.hi = N3.frac (819989229903) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (819989229903 : Int) * 549755813888 = (819989229903 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082E0AtanValue.hi = q11EdgeS002G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082E0_exact : edge (q11EdgeS002G028082X) q11EdgeS002G028082Y = q11EdgeS002G028082E0 := by
  rw [q11EdgeS002G028082E0U_exact]
  exact q11EdgeS002G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
