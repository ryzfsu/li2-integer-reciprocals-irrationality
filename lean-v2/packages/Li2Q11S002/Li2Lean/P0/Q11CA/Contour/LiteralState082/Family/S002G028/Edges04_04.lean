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
def q11EdgeS002G028082P04U : Rat := ((128916948334022165731 : Rat) / 78668547729368845000)
def q11EdgeS002G028082P04LogArgument : Rat := ((16842268524599374832391287675627630764361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082P04AtanArgument : Rat := ((128916948334022165731 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082P04U_exact : q11EdgeS002G028082X - pinnedEdge 4 = q11EdgeS002G028082P04U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (24 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (128916948334022165731 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 4) = N3.frac (128916948334022165731) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P04U = N3.frac (128916948334022165731) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (128916948334022165731 : Int) * 78668547729368845000 = (128916948334022165731 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 4) = q11EdgeS002G028082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P04LogArgument_exact : q11EdgeS002G028082P04U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P04LogArgument := by
  have hBridge1 : q11EdgeS002G028082P04U = N3.frac (128916948334022165731) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (128916948334022165731 : Int) * (128916948334022165731 : Int) * (6188740401847984058415342056634025000000 : Int) = (16619579567756940452352225175627630764361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082P04U * q11EdgeS002G028082P04U) = N3.frac (16619579567756940452352225175627630764361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04U ^ 2) = (q11EdgeS002G028082P04U * q11EdgeS002G028082P04U) := pow_two q11EdgeS002G028082P04U
  have hBridge8 : (q11EdgeS002G028082P04U ^ 2) = N3.frac (16619579567756940452352225175627630764361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((16619579567756940452352225175627630764361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P04U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P04LogArgument = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 = (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P04U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P04AtanArgument_exact : q11EdgeS002G028082P04U / q11EdgeS002G028082Y = q11EdgeS002G028082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P04U = N3.frac (128916948334022165731) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (128916948334022165731 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (128916948334022165731 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P04U / q11EdgeS002G028082Y) = N3.frac (128916948334022165731) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P04AtanArgument = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (128916948334022165731 : Int) * 14922766393750000000 = (128916948334022165731 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P04U / q11EdgeS002G028082Y) = q11EdgeS002G028082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P04LogK : Int := 2
def q11EdgeS002G028082P04LogDown : Rat := ((748062969137 : Rat) / 1099511627776)
def q11EdgeS002G028082P04LogUp : Rat := ((374031484569 : Rat) / 549755813888)
def q11EdgeS002G028082P04LogY : Rat := ((-351448658639 : Rat) / 1847574596913)
theorem q11EdgeS002G028082P04LogK_exact : logRed q11EdgeS002G028082P04LogArgument = q11EdgeS002G028082P04LogK := by
  have hBridge1 : q11EdgeS002G028082P04LogArgument = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2908865838002292232920701795120888850759 : Int) * 16842268524599374832391287675627630764361 + (7916295783070687870451982581784826334401 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P04LogArgument.num = (16842268524599374832391287675627630764361 : Int) ∧ q11EdgeS002G028082P04LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (-2908865838002292232920701795120888850759) (7916295783070687870451982581784826334401) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16842268524599374832391287675627630764361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16842268524599374832391287675627630764361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16842268524599374832391287675627630764361 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12377480803695968116830684113268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16842268524599374832391287675627630764361 : Int) * 1 * (12377480803695968116830684113268050000000 : Int) = (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P04LogArgument / pow2z (1 : Int)) = N3.frac (16842268524599374832391287675627630764361) (12377480803695968116830684113268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12377480803695968116830684113268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12377480803695968116830684113268049999999 rfl
  have hInt41 : (4 : Int) * 12377480803695968116830684113268050000000 < (16842268524599374832391287675627630764361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016882359014252029851126573810692293082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16842268524599374832391287675627630764361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G028082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G028082P04LogDown_exact : rdn (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK) = q11EdgeS002G028082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogArgument = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16842268524599374832391287675627630764361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK) = N3.frac (16842268524599374832391287675627630764361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748062969137 : Int) * 24754961607391936233661368226536100000000 ≤ (16842268524599374832391287675627630764361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24694614410415762633556785448512498491136 rfl
  have hInt18 : (16842268524599374832391287675627630764361 : Int) * 1099511627776 < ((748062969137 : Int)+1) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60347196976173600104582778023601508863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK)) = N3.frac (748062969137) 1099511627776 := root129_rdn_cert (748062969137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P04LogDown = N3.frac (748062969137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748062969137 : Int) * 1099511627776 = (748062969137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK)) = q11EdgeS002G028082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P04LogUp_exact : rup (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK) = q11EdgeS002G028082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogArgument = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16842268524599374832391287675627630764361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (16842268524599374832391287675627630764361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK) = N3.frac (16842268524599374832391287675627630764361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748062969138 : Int)-1) * 24754961607391936233661368226536100000000 < (16842268524599374832391287675627630764361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24694614410415762633556785448512498491135 rfl
  have hInt18 : (16842268524599374832391287675627630764361 : Int) * 1099511627776 ≤ (748062969138 : Int) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60347196976173600104582778023601508864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK)) = N3.frac (748062969138) 1099511627776 := root129_rup_cert (748062969138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P04LogUp = N3.frac (374031484569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748062969138 : Int) * 549755813888 = (374031484569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P04LogArgument / pow2z q11EdgeS002G028082P04LogK)) = q11EdgeS002G028082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P04LogY_exact : logCoordinate q11EdgeS002G028082P04LogDown = q11EdgeS002G028082P04LogY := by
  have hBridge1 : q11EdgeS002G028082P04LogDown = N3.frac (748062969137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748062969137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351448658639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P04LogDown - (1 : Rat)) = N3.frac (-351448658639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748062969137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847574596913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P04LogDown + (1 : Rat)) = N3.frac (1847574596913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351448658639 : Int) * 1099511627776 * (1847574596913 : Int) = (-351448658639 : Int) * 1099511627776 * (1847574596913 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P04LogDown - (1 : Rat)) / (q11EdgeS002G028082P04LogDown + (1 : Rat))) = N3.frac (-351448658639) (1847574596913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P04LogDown = ((q11EdgeS002G028082P04LogDown - (1 : Rat)) / (q11EdgeS002G028082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P04LogDown = N3.frac (-351448658639) (1847574596913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt23 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351448658639 : Int) * 1847574596913 = (-351448658639 : Int) * 1847574596913 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P04LogDown = q11EdgeS002G028082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P04LogH0 : Rat := ((60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716 : Rat) / 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955)
def q11EdgeS002G028082P04LogH1 : Rat := ((5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641 : Rat) / 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195)
def q11EdgeS002G028082P04LogH2 : Rat := ((1048046224361573547566136362806917669153938685086068375971900379747199258656 : Rat) / 5104478379823788382777961520561223892738992940930754797964736381457794966155)
def q11EdgeS002G028082P04LogH3 : Rat := ((43962747015028424127488805920129003471510742869885 : Rat) / 299073132613494018810824753953119243924960746561199)
def q11EdgeS002G028082P04LogH4 : Rat := ((1431870231098998143126524 : Rat) / 12516283600913526240141753)
def q11EdgeS002G028082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P04LogP1 : Rat := ((123516159659152349332321 : Rat) / 3413531891158234429129569)
def q11EdgeS002G028082P04LogP2 : Rat := ((15256241696945214205190828580396136654495247041 : Rat) / 11652199971954312421200964439731918594478990125761)
def q11EdgeS002G028082P04LogP3 : Rat := ((1884392385238502448580562572908186679910033169261803544568964300912161 : Rat) / 39775156206419130255412687173204342021342802137122764659465478297073727009)
def q11EdgeS002G028082P04LogP4 : Rat := ((232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681 : Rat) / 135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121)
def q11EdgeS002G028082P04LogP5 : Rat := ((28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601 : Rat) / 463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849)
def q11EdgeS002G028082P04LogP6 : Rat := ((3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921 : Rat) / 1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081)
theorem q11EdgeS002G028082P04LogH6_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 6 0 = q11EdgeS002G028082P04LogH6 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P04LogH5_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 5 1 = q11EdgeS002G028082P04LogH5 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3413531891158234429129569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH6)) = q11EdgeS002G028082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 5 0 q11EdgeS002G028082P04LogH6 q11EdgeS002G028082P04LogH5 q11EdgeS002G028082P04LogH6_exact hBridge32
theorem q11EdgeS002G028082P04LogH4_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 4 2 = q11EdgeS002G028082P04LogH4 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH4 = N3.frac (1431870231098998143126524) (12516283600913526240141753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37548850802740578720425259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (1 : Int) * (37548850802740578720425259 : Int) = (123516159659152349332321 : Int) * 3413531891158234429129569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH5) = N3.frac (123516159659152349332321) (37548850802740578720425259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37548850802740578720425259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12516283600913526240141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37548850802740578720425259 + (123516159659152349332321 : Int) * 9) * (12516283600913526240141753 : Int) = (1431870231098998143126524 : Int) * 9 * 37548850802740578720425259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH5)) = N3.frac (1431870231098998143126524) (12516283600913526240141753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12516283600913526240141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12516283600913526240141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1431870231098998143126524 : Int) * 12516283600913526240141753 = (1431870231098998143126524 : Int) * 12516283600913526240141753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH5)) = q11EdgeS002G028082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 4 1 q11EdgeS002G028082P04LogH5 q11EdgeS002G028082P04LogH4 q11EdgeS002G028082P04LogH5_exact hBridge32
theorem q11EdgeS002G028082P04LogH3_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 3 3 = q11EdgeS002G028082P04LogH3 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH3 = N3.frac (43962747015028424127488805920129003471510742869885) (299073132613494018810824753953119243924960746561199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH4 = N3.frac (1431870231098998143126524) (12516283600913526240141753) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12516283600913526240141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42724733230499145544403536279017034846422963794457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (1431870231098998143126524 : Int) * (42724733230499145544403536279017034846422963794457 : Int) = (176859112075611226155038520158852660726825582204 : Int) * 3413531891158234429129569 * 12516283600913526240141753 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH4) = N3.frac (176859112075611226155038520158852660726825582204) (42724733230499145544403536279017034846422963794457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42724733230499145544403536279017034846422963794457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (299073132613494018810824753953119243924960746561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42724733230499145544403536279017034846422963794457 + (176859112075611226155038520158852660726825582204 : Int) * 7) * (299073132613494018810824753953119243924960746561199 : Int) = (43962747015028424127488805920129003471510742869885 : Int) * 7 * 42724733230499145544403536279017034846422963794457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH4)) = N3.frac (43962747015028424127488805920129003471510742869885) (299073132613494018810824753953119243924960746561199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (299073132613494018810824753953119243924960746561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (299073132613494018810824753953119243924960746561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43962747015028424127488805920129003471510742869885 : Int) * 299073132613494018810824753953119243924960746561199 = (43962747015028424127488805920129003471510742869885 : Int) * 299073132613494018810824753953119243924960746561199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH4)) = q11EdgeS002G028082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 3 2 q11EdgeS002G028082P04LogH4 q11EdgeS002G028082P04LogH3 q11EdgeS002G028082P04LogH4_exact hBridge32
theorem q11EdgeS002G028082P04LogH2_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 2 4 = q11EdgeS002G028082P04LogH2 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH2 = N3.frac (1048046224361573547566136362806917669153938685086068375971900379747199258656) (5104478379823788382777961520561223892738992940930754797964736381457794966155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH3 = N3.frac (43962747015028424127488805920129003471510742869885) (299073132613494018810824753953119243924960746561199) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (299073132613494018810824753953119243924960746561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1020895675964757676555592304112244778547798588186150959592947276291558993231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (43962747015028424127488805920129003471510742869885 : Int) * (1020895675964757676555592304112244778547798588186150959592947276291558993231 : Int) = (5430109679363174202108811738934578121228019379983483275790620691128053085 : Int) * 3413531891158234429129569 * 299073132613494018810824753953119243924960746561199 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH3) = N3.frac (5430109679363174202108811738934578121228019379983483275790620691128053085) (1020895675964757676555592304112244778547798588186150959592947276291558993231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1020895675964757676555592304112244778547798588186150959592947276291558993231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5104478379823788382777961520561223892738992940930754797964736381457794966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1020895675964757676555592304112244778547798588186150959592947276291558993231 + (5430109679363174202108811738934578121228019379983483275790620691128053085 : Int) * 5) * (5104478379823788382777961520561223892738992940930754797964736381457794966155 : Int) = (1048046224361573547566136362806917669153938685086068375971900379747199258656 : Int) * 5 * 1020895675964757676555592304112244778547798588186150959592947276291558993231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH3)) = N3.frac (1048046224361573547566136362806917669153938685086068375971900379747199258656) (5104478379823788382777961520561223892738992940930754797964736381457794966155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5104478379823788382777961520561223892738992940930754797964736381457794966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5104478379823788382777961520561223892738992940930754797964736381457794966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1048046224361573547566136362806917669153938685086068375971900379747199258656 : Int) * 5104478379823788382777961520561223892738992940930754797964736381457794966155 = (1048046224361573547566136362806917669153938685086068375971900379747199258656 : Int) * 5104478379823788382777961520561223892738992940930754797964736381457794966155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH3)) = q11EdgeS002G028082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 2 3 q11EdgeS002G028082P04LogH3 q11EdgeS002G028082P04LogH2 q11EdgeS002G028082P04LogH3_exact hBridge32
theorem q11EdgeS002G028082P04LogH1_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 1 5 = q11EdgeS002G028082P04LogH1 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH1 = N3.frac (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641) (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH2 = N3.frac (1048046224361573547566136362806917669153938685086068375971900379747199258656) (5104478379823788382777961520561223892738992940930754797964736381457794966155) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5104478379823788382777961520561223892738992940930754797964736381457794966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (1048046224361573547566136362806917669153938685086068375971900379747199258656 : Int) * (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) = (129450644778415922788172960544685428422349303400122963818776321799996065512552945916129987779820576 : Int) * 3413531891158234429129569 * 5104478379823788382777961520561223892738992940930754797964736381457794966155 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH2) = N3.frac (129450644778415922788172960544685428422349303400122963818776321799996065512552945916129987779820576) (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 + (129450644778415922788172960544685428422349303400122963818776321799996065512552945916129987779820576 : Int) * 3) * (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) = (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641 : Int) * 3 * 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH2)) = N3.frac (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641) (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641 : Int) * 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 = (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641 : Int) * 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH2)) = q11EdgeS002G028082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 1 4 q11EdgeS002G028082P04LogH2 q11EdgeS002G028082P04LogH1 q11EdgeS002G028082P04LogH2_exact hBridge32
theorem q11EdgeS002G028082P04LogH0_exact : hsum (q11EdgeS002G028082P04LogY ^ 2) 0 6 = q11EdgeS002G028082P04LogH0 := by
  have hBridge1 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt2 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge6 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge8 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P04LogH0 = N3.frac (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716) (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P04LogH1 = N3.frac (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641) (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195) := rfl
  have hInt19 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123516159659152349332321 : Int) * (5937550557197154865282683379533912957693632790585896209870575262424176591973336763043701916601399641 : Int) * (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) = (733383442607052773743815724539343139403290895645006423687695659141733605946843664158755471829026972095359653679800439096761 : Int) * 3413531891158234429129569 * 17424299737256216827483531256967682587813850461557319738155396821872541579382351451382715786464737195 := rfl
  have hBridge23 : ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH1) = N3.frac (733383442607052773743815724539343139403290895645006423687695659141733605946843664158755471829026972095359653679800439096761) (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 + (733383442607052773743815724539343139403290895645006423687695659141733605946843664158755471829026972095359653679800439096761 : Int) * 1) * (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) = (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716 : Int) * 1 * 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH1)) = N3.frac (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716) (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716 : Int) * 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 = (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716 : Int) * 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P04LogY ^ 2) * q11EdgeS002G028082P04LogH1)) = q11EdgeS002G028082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 0 5 q11EdgeS002G028082P04LogH1 q11EdgeS002G028082P04LogH0 q11EdgeS002G028082P04LogH1_exact hBridge32
theorem q11EdgeS002G028082P04LogP0_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P04LogP0 := by
  have hBridge1 : q11EdgeS002G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P04LogP1_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P04LogP1 := by
  have hBridge1 : q11EdgeS002G028082P04LogP1 = N3.frac (123516159659152349332321) (3413531891158234429129569) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123516159659152349332321 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP0 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123516159659152349332321 : Int) * 3413531891158234429129569 = (123516159659152349332321 : Int) * 3413531891158234429129569 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP0 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 0 q11EdgeS002G028082P04LogP0 q11EdgeS002G028082P04LogP1 q11EdgeS002G028082P04LogP0_exact hBridge19
theorem q11EdgeS002G028082P04LogP2_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P04LogP2 := by
  have hBridge1 : q11EdgeS002G028082P04LogP2 = N3.frac (15256241696945214205190828580396136654495247041) (11652199971954312421200964439731918594478990125761) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP1 = N3.frac (123516159659152349332321) (3413531891158234429129569) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11652199971954312421200964439731918594478990125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123516159659152349332321 : Int) * (123516159659152349332321 : Int) * (11652199971954312421200964439731918594478990125761 : Int) = (15256241696945214205190828580396136654495247041 : Int) * 3413531891158234429129569 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP1 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (15256241696945214205190828580396136654495247041) (11652199971954312421200964439731918594478990125761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11652199971954312421200964439731918594478990125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11652199971954312421200964439731918594478990125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15256241696945214205190828580396136654495247041 : Int) * 11652199971954312421200964439731918594478990125761 = (15256241696945214205190828580396136654495247041 : Int) * 11652199971954312421200964439731918594478990125761 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP1 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 1 q11EdgeS002G028082P04LogP1 q11EdgeS002G028082P04LogP2 q11EdgeS002G028082P04LogP1_exact hBridge19
theorem q11EdgeS002G028082P04LogP3_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P04LogP3 := by
  have hBridge1 : q11EdgeS002G028082P04LogP3 = N3.frac (1884392385238502448580562572908186679910033169261803544568964300912161) (39775156206419130255412687173204342021342802137122764659465478297073727009) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP2 = N3.frac (15256241696945214205190828580396136654495247041) (11652199971954312421200964439731918594478990125761) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (11652199971954312421200964439731918594478990125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39775156206419130255412687173204342021342802137122764659465478297073727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15256241696945214205190828580396136654495247041 : Int) * (123516159659152349332321 : Int) * (39775156206419130255412687173204342021342802137122764659465478297073727009 : Int) = (1884392385238502448580562572908186679910033169261803544568964300912161 : Int) * 11652199971954312421200964439731918594478990125761 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP2 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (1884392385238502448580562572908186679910033169261803544568964300912161) (39775156206419130255412687173204342021342802137122764659465478297073727009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39775156206419130255412687173204342021342802137122764659465478297073727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39775156206419130255412687173204342021342802137122764659465478297073727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1884392385238502448580562572908186679910033169261803544568964300912161 : Int) * 39775156206419130255412687173204342021342802137122764659465478297073727009 = (1884392385238502448580562572908186679910033169261803544568964300912161 : Int) * 39775156206419130255412687173204342021342802137122764659465478297073727009 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP2 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 2 q11EdgeS002G028082P04LogP2 q11EdgeS002G028082P04LogP3 q11EdgeS002G028082P04LogP2_exact hBridge19
theorem q11EdgeS002G028082P04LogP4_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P04LogP4 := by
  have hBridge1 : q11EdgeS002G028082P04LogP4 = N3.frac (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681) (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP3 = N3.frac (1884392385238502448580562572908186679910033169261803544568964300912161) (39775156206419130255412687173204342021342802137122764659465478297073727009) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (39775156206419130255412687173204342021342802137122764659465478297073727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1884392385238502448580562572908186679910033169261803544568964300912161 : Int) * (123516159659152349332321 : Int) * (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 : Int) = (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681 : Int) * 39775156206419130255412687173204342021342802137122764659465478297073727009 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP3 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681) (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681 : Int) * 135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 = (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681 : Int) * 135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP3 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 3 q11EdgeS002G028082P04LogP3 q11EdgeS002G028082P04LogP4 q11EdgeS002G028082P04LogP3_exact hBridge19
theorem q11EdgeS002G028082P04LogP5_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P04LogP5 := by
  have hBridge1 : q11EdgeS002G028082P04LogP5 = N3.frac (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601) (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP4 = N3.frac (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681) (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232752910715609789154661067143750586246105908814445817078958316278201150287695551259619255681 : Int) * (123516159659152349332321 : Int) * (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 : Int) = (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601 : Int) * 135773764186412079175196347456891033151796237362784309647964131079526298021161180140644538595829121 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP4 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601) (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601 : Int) * 463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 = (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601 : Int) * 463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP4 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 4 q11EdgeS002G028082P04LogP4 q11EdgeS002G028082P04LogP5 q11EdgeS002G028082P04LogP4_exact hBridge19
theorem q11EdgeS002G028082P04LogP6_exact : (q11EdgeS002G028082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P04LogP6 := by
  have hBridge1 : q11EdgeS002G028082P04LogP6 = N3.frac (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921) (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081) := rfl
  have hBridge2 : q11EdgeS002G028082P04LogP5 = N3.frac (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601) (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849) := rfl
  have hBridge3 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hInt4 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge8 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge10 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge9.trans hBridge8
  have hInt11 : (463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28748745681081690411313735491048900715433270652490731508923458131735722538275631783500415138541263796910675336165601 : Int) * (123516159659152349332321 : Int) * (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 : Int) = (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921 : Int) * 463468074032915385198959343989673501064972470461306439755638272430230670979030943118991409956667925326320465964329892378849 * 3413531891158234429129569 := rfl
  have hBridge15 : (q11EdgeS002G028082P04LogP5 * (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921) (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921 : Int) * 1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 = (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921 : Int) * 1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 := rfl
  have hBridge19 : (q11EdgeS002G028082P04LogP5 * (q11EdgeS002G028082P04LogY ^ 2)) = q11EdgeS002G028082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04LogY ^ 2) 5 q11EdgeS002G028082P04LogP5 q11EdgeS002G028082P04LogP6 q11EdgeS002G028082P04LogP5_exact hBridge19
def q11EdgeS002G028082P04LogPositive : QI := ⟨((1100787207081 : Rat) / 1099511627776), ((1100787209031 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P04LogPositive_exact : logPos q11EdgeS002G028082P04LogArgument q11EdgeS002G028082P04LogK = q11EdgeS002G028082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P04LogArgument q11EdgeS002G028082P04LogK q11EdgeS002G028082P04LogDown q11EdgeS002G028082P04LogUp q11EdgeS002G028082P04LogY q11EdgeS002G028082P04LogH0 q11EdgeS002G028082P04LogP6 q11EdgeS002G028082P04LogPositive
    q11EdgeS002G028082P04LogDown_exact q11EdgeS002G028082P04LogUp_exact q11EdgeS002G028082P04LogY_exact q11EdgeS002G028082P04LogH0_exact q11EdgeS002G028082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04LogDown = N3.frac (748062969137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P04LogUp = N3.frac (374031484569) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P04LogY = N3.frac (-351448658639) (1847574596913) := rfl
  have hBridge7 : q11EdgeS002G028082P04LogH0 = N3.frac (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716) (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955) := rfl
  have hBridge8 : q11EdgeS002G028082P04LogP6 = N3.frac (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921) (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748062969137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748062969136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847574596913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847574596912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351448658639 : Int) * 1 < (0 : Int) * 1847574596913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351448658638 rfl
  have hBridge16 : q11EdgeS002G028082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082P04LogY) = N3.frac (351448658639) (1847574596913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351448658639) (1847574596913))
  have hInt18 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351448658639 : Int) * (60211786276831193874276931536547442442741424604845999525661273954354669714922481364429319749601410722306486119102136627715716 : Int) * (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) = (-21161351521250471010547581194540435851687531239293077152458884990725855984175382597394158953720647153256726662807918712849599298819470524 : Int) * 1847574596913 * 59478402834224141100533115812008099303338133709200993101973578295212936108975637700270564277772383750211126465422336188618955 := rfl
  have hBridge22 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0) = N3.frac (-21161351521250471010547581194540435851687531239293077152458884990725855984175382597394158953720647153256726662807918712849599298819470524) (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21161351521250471010547581194540435851687531239293077152458884990725855984175382597394158953720647153256726662807918712849599298819470524 : Int) * (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) = (-42322703042500942021095162389080871703375062478586154304917769981451711968350765194788317907441294306513453325615837425699198597638941048 : Int) * 1 * 109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) = N3.frac (-42322703042500942021095162389080871703375062478586154304917769981451711968350765194788317907441294306513453325615837425699198597638941048) (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2922979504195009811127768535563920791177230422555994011834807072827987356369852814439335994881556385719784334111784169984334563293330255707884082222547404867953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351448658639 : Int) * (3550934661544852620875015760787312461610412884369561577078028084770896725531242009309463002013724078169438608036710740709632090536637689921 : Int) * (2922979504195009811127768535563920791177230422555994011834807072827987356369852814439335994881556385719784334111784169984334563293330255707884082222547404867953 : Int) = (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 1847574596913 * 1582063051245042257195576288787832867298170522535569830253193099114695803534492604493650575707988036277584354158520620099284606716189883017856086081 := rfl
  have hBridge32 : ((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) = N3.frac (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519) (2922979504195009811127768535563920791177230422555994011834807072827987356369852814439335994881556385719784334111784169984334563293330255707884082222547404867953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1847574596913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351448658639 : Int) * (-351448658639 : Int) * (3413531891158234429129569 : Int) = (123516159659152349332321 : Int) * 1847574596913 * 1847574596913 := rfl
  have hBridge37 : (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) = N3.frac (123516159659152349332321) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082P04LogY ^ 2) = (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogY) := pow_two q11EdgeS002G028082P04LogY
  have hBridge39 : (q11EdgeS002G028082P04LogY ^ 2) = N3.frac (123516159659152349332321) (3413531891158234429129569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3413531891158234429129569 - (123516159659152349332321 : Int) * 1) * (3413531891158234429129569 : Int) = (3290015731499082079797248 : Int) * 1 * 3413531891158234429129569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2)) = N3.frac (3290015731499082079797248) (3413531891158234429129569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2922979504195009811127768535563920791177230422555994011834807072827987356369852814439335994881556385719784334111784169984334563293330255707884082222547404867953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3413531891158234429129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2817213624562908549914384219696082374312581261165139062244138715318194061241015258545906024073280737675497565998068689929000713465605429542952204479462402686976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3290015731499082079797248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 3413531891158234429129569 * (2817213624562908549914384219696082374312581261165139062244138715318194061241015258545906024073280737675497565998068689929000713465605429542952204479462402686976 : Int) = (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 2922979504195009811127768535563920791177230422555994011834807072827987356369852814439335994881556385719784334111784169984334563293330255707884082222547404867953 * (3290015731499082079797248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))) = N3.frac (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519) (2817213624562908549914384219696082374312581261165139062244138715318194061241015258545906024073280737675497565998068689929000713465605429542952204479462402686976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2817213624562908549914384219696082374312581261165139062244138715318194061241015258545906024073280737675497565998068689929000713465605429542952204479462402686976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * (1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 : Int) = (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 1 * 2817213624562908549914384219696082374312581261165139062244138715318194061241015258545906024073280737675497565998068689929000713465605429542952204479462402686976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2)))) = N3.frac (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519) (1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G028082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((374031484569 : Int) * 1099511627776 - (748062969137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748062969137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748062969137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748062969137 : Int) = (1 : Int) * 1099511627776 * (748062969137 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) / q11EdgeS002G028082P04LogDown) = N3.frac (1) (748062969137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42322703042500942021095162389080871703375062478586154304917769981451711968350765194788317907441294306513453325615837425699198597638941048 : Int) * 1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 - (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915) * (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) = (-18987594426777924214851815542676381539754325124943336187184344423831894940084126016122187894879295214331523475290762746233730191177432621330491803434173813618061 : Int) * 109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 * 1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) = N3.frac (-18987594426777924214851815542676381539754325124943336187184344423831894940084126016122187894879295214331523475290762746233730191177432621330491803434173813618061) (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18987594426777924214851815542676381539754325124943336187184344423831894940084126016122187894879295214331523475290762746233730191177432621330491803434173813618061 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) * (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Int) = (4707187118983423994886689581985280991060085586740397757717707069678266741314639731874841213535273918556477350759940764128139177373990746945566673092779788421709279706191634947 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogK : Rat) * L2.lo)) = N3.frac (4707187118983423994886689581985280991060085586740397757717707069678266741314639731874841213535273918556477350759940764128139177373990746945566673092779788421709279706191634947) (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42322703042500942021095162389080871703375062478586154304917769981451711968350765194788317907441294306513453325615837425699198597638941048 : Int) * 1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 + (1247971223714669909141467899596685059202748790006645425424586379431901837813152348859497922707121483141705981358161275092044329206290721807867059877519 : Int) * 109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915) * (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) = (-18987594339419938554824921902773628567986370980750920886719164644110848379850997369201523474714440624833019655371344051162440934734329576890141276883479622191731 : Int) * 109890786141470704254911107655778810755456228503118722389678127423554286149043886465414514106544368872859473258000339215994438522276285915 * 1408606812281454274957192109848041187156290630582569531122069357659097030620507629272953012036640368837748782999034344964500356732802714771476102239731201343488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) = N3.frac (-18987594339419938554824921902773628567986370980750920886719164644110848379850997369201523474714440624833019655371344051162440934734329576890141276883479622191731) (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748062969137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-18987594339419938554824921902773628567986370980750920886719164644110848379850997369201523474714440624833019655371344051162440934734329576890141276883479622191731 : Int) * 748062969137 + (1 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) * (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) = (-18987594339354033356380562217544209803684122688547243904496447258103253950143265159292121510630631944361094539018381702528110446560072369933309735521731314059891 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 * 748062969137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) / q11EdgeS002G028082P04LogDown)) = N3.frac (-18987594339354033356380562217544209803684122688547243904496447258103253950143265159292121510630631944361094539018381702528110446560072369933309735521731314059891) (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18987594339354033356380562217544209803684122688547243904496447258103253950143265159292121510630631944361094539018381702528110446560072369933309735521731314059891 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080) * (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Int) = (4707187127320815930098811145133004526151219265566296420836912307054424583676033251454366510356114640070181235563230737341741449353064524673141697972591904052066385643842428413 : Int) * 49301238429850899623501723844681441550470172070389933589272427518068396071717767024553355421282412909321207404966202073757512485648095017001663578390592047022080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) / q11EdgeS002G028082P04LogDown)) + ((q11EdgeS002G028082P04LogK : Rat) * L2.hi)) = N3.frac (4707187127320815930098811145133004526151219265566296420836912307054424583676033251454366510356114640070181235563230737341741449353064524673141697972591904052066385643842428413) (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100787207081 : Int) * 4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 ≤ (4707187118983423994886689581985280991060085586740397757717707069678266741314639731874841213535273918556477350759940764128139177373990746945566673092779788421709279706191634947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1272829336852842186780885223937581436495952191825858562011191201953495097226420328055971878554784683424838307900019185809571981203646270340313857979034817999247566370737487872 rfl
  have hInt115 : (4707187118983423994886689581985280991060085586740397757717707069678266741314639731874841213535273918556477350759940764128139177373990746945566673092779788421709279706191634947 : Int) * 1099511627776 < ((1100787207081 : Int)+1) * 4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3428903148904117692474573974506922495548093453925134555251880575206042797186361103576390050507335077977406966163682641598027705003943357593346990485033790000752433629262512127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogK : Rat) * L2.lo))) = N3.frac (1100787207081) 1099511627776 := root129_rdn_cert (1100787207081 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100787209031 : Int)-1) * 4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 < (4707187127320815930098811145133004526151219265566296420836912307054424583676033251454366510356114640070181235563230737341741449353064524673141697972591904052066385643842428413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4655592688112549260833985872476865593730012215359881091168081985497935259296996265434711688842230781368947165972429376761065920655091314401238219289591695674146255630382399487 rfl
  have hInt119 : (4707187127320815930098811145133004526151219265566296420836912307054424583676033251454366510356114640070181235563230737341741449353064524673141697972591904052066385643842428413 : Int) * 1099511627776 ≤ (1100787209031 : Int) * 4701732485756959879255459198444503932044045645750993117263071777159537894412781431632361929062119761402245274063701827407599686207589627933660848464068608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46139797644410618421473325967638338314033430391112026094989791661602635115785166197650240219888980033298108091272450646533765552498313532422629174476912325853744369617600512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) / q11EdgeS002G028082P04LogDown)) + ((q11EdgeS002G028082P04LogK : Rat) * L2.hi))) = N3.frac (1100787209031) 1099511627776 := root129_rup_cert (1100787209031 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082P04LogPositive.lo = N3.frac (1100787207081) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G028082P04LogPositive.hi = N3.frac (1100787209031) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100787207081 : Int) * 1099511627776 = (1100787207081 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogK : Rat) * L2.lo))) = q11EdgeS002G028082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100787209031 : Int) * 1099511627776 = (1100787209031 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082P04LogY * q11EdgeS002G028082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P04LogY) * q11EdgeS002G028082P04LogP6) / ((1 : Rat) - (q11EdgeS002G028082P04LogY ^ 2))))) + ((q11EdgeS002G028082P04LogUp - q11EdgeS002G028082P04LogDown) / q11EdgeS002G028082P04LogDown)) + ((q11EdgeS002G028082P04LogK : Rat) * L2.hi))) = q11EdgeS002G028082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082P04LogValue : QI := ⟨((1100787207081 : Rat) / 1099511627776), ((1100787209031 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P04LogValue_exact : logI q11EdgeS002G028082P04LogArgument = q11EdgeS002G028082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P04LogArgument q11EdgeS002G028082P04LogK q11EdgeS002G028082P04LogPositive q11EdgeS002G028082P04LogValue q11EdgeS002G028082P04LogK_exact q11EdgeS002G028082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04LogArgument = N3.frac (16842268524599374832391287675627630764361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (16842268524599374832391287675627630764361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16842268524599374832391287675627630764360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P04LogPositive.lo = N3.frac (1100787207081) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082P04LogPositive.hi = N3.frac (1100787209031) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082P04LogValue.lo = N3.frac (1100787207081) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082P04LogValue.hi = N3.frac (1100787209031) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1100787207081 : Int) * 1099511627776 = (1100787207081 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082P04LogPositive.lo = q11EdgeS002G028082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1100787209031 : Int) * 1099511627776 = (1100787209031 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082P04LogPositive.hi = q11EdgeS002G028082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P04AtanMagnitude : Rat := ((128916948334022165731 : Rat) / 14922766393750000000)
def q11EdgeS002G028082P04AtanReduced : Rat := ((14922766393750000000 : Rat) / 128916948334022165731)
def q11EdgeS002G028082P04AtanRatio : Rat := ((14922766393750000000 : Rat) / 128916948334022165731)
def q11EdgeS002G028082P04AtanDown : Rat := ((31818460219 : Rat) / 274877906944)
def q11EdgeS002G028082P04AtanUp : Rat := ((127273840877 : Rat) / 1099511627776)
def q11EdgeS002G028082P04AtanIndex : Nat := 0
theorem q11EdgeS002G028082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P04AtanArgument = q11EdgeS002G028082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P04AtanArgument = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (128916948334022165731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128916948334022165731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P04AtanMagnitude = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128916948334022165731 : Int) * 14922766393750000000 = (128916948334022165731 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082P04AtanArgument = q11EdgeS002G028082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P04AtanMagnitude = q11EdgeS002G028082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P04AtanMagnitude = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (128916948334022165731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113994181940272165730 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (128916948334022165731 : Int) = (14922766393750000000 : Int) * 1 * (128916948334022165731 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P04AtanMagnitude) = N3.frac (14922766393750000000) (128916948334022165731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P04AtanReduced = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hInt14 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 128916948334022165731 = (14922766393750000000 : Int) * 128916948334022165731 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P04AtanMagnitude) = q11EdgeS002G028082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P04AtanIndex_exact : atIdx q11EdgeS002G028082P04AtanReduced = q11EdgeS002G028082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P04AtanReduced = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (128916948334022165731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128916948334022165730 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 128916948334022165731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9534817184022165730 rfl
  have hBridge13 : q11EdgeS002G028082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082P04AtanIndex]
theorem q11EdgeS002G028082P04AtanRatio_exact : (q11EdgeS002G028082P04AtanReduced - (q11EdgeS002G028082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P04AtanReduced * ((q11EdgeS002G028082P04AtanIndex : Rat) / 4)) = q11EdgeS002G028082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P04AtanReduced = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 128916948334022165731) * (128916948334022165731 : Int) = (14922766393750000000 : Int) * 128916948334022165731 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082P04AtanReduced - ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (128916948334022165731) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 128916948334022165731 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082P04AtanReduced * ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P04AtanReduced * ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (128916948334022165731 : Int) = (14922766393750000000 : Int) * 128916948334022165731 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P04AtanReduced - ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P04AtanReduced * ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (128916948334022165731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P04AtanRatio = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hInt35 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (128916948334022165731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 128916948334022165731 = (14922766393750000000 : Int) * 128916948334022165731 := rfl
  have hBridge38 : ((q11EdgeS002G028082P04AtanReduced - ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P04AtanReduced * ((q11EdgeS002G028082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P04AtanDown_exact : rdn q11EdgeS002G028082P04AtanRatio = q11EdgeS002G028082P04AtanDown := by
  have hBridge1 : q11EdgeS002G028082P04AtanRatio = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hInt2 : 0 < (128916948334022165731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127273840876 : Int) * 128916948334022165731 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29201434495805779644 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((127273840876 : Int)+1) * 128916948334022165731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99715513838216386086 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P04AtanRatio) = N3.frac (127273840876) 1099511627776 := root129_rdn_cert (127273840876 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127273840876 : Int) * 274877906944 = (31818460219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P04AtanRatio) = q11EdgeS002G028082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P04AtanUp_exact : rup q11EdgeS002G028082P04AtanRatio = q11EdgeS002G028082P04AtanUp := by
  have hBridge1 : q11EdgeS002G028082P04AtanRatio = N3.frac (14922766393750000000) (128916948334022165731) := rfl
  have hInt2 : 0 < (128916948334022165731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127273840877 : Int)-1) * 128916948334022165731 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29201434495805779643 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (127273840877 : Int) * 128916948334022165731 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99715513838216386087 rfl
  have hBridge5 : (rup q11EdgeS002G028082P04AtanRatio) = N3.frac (127273840877) 1099511627776 := root129_rup_cert (127273840877 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P04AtanUp = N3.frac (127273840877) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127273840877 : Int) * 1099511627776 = (127273840877 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P04AtanRatio) = q11EdgeS002G028082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P04AtanH0 : Rat := ((1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579 : Rat) / (495 * 2 ^ 380))
def q11EdgeS002G028082P04AtanH1 : Rat := ((5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781 : Rat) / (495 * 2 ^ 304))
def q11EdgeS002G028082P04AtanH2 : Rat := ((42300049336045847658917585276235783155832756127403641909467923845584619 : Rat) / (495 * 2 ^ 228))
def q11EdgeS002G028082P04AtanH3 : Rat := ((559364478240678334745623835164008797282389616335 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G028082P04AtanH4 : Rat := ((822024771288684787858847 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G028082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P04AtanP1 : Rat := ((1012414410708085527961 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G028082P04AtanP2 : Rat := ((1024982939009400084541733750927808112817521 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G028082P04AtanP3 : Rat := ((1037707498183043356564758017027275380895373842038503408536204681 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G028082P04AtanP4 : Rat := ((1050590025260347573560957817952349214429680895835482785478473328277509775729044585441 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G028082P04AtanP5 : Rat := ((1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G028082P04AtanP6 : Rat := ((1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G028082P04AtanH6_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 6 0 = q11EdgeS002G028082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P04AtanH5_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 5 1 = q11EdgeS002G028082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1012414410708085527961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH6)) = q11EdgeS002G028082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 5 0 q11EdgeS002G028082P04AtanH6 q11EdgeS002G028082P04AtanH5 q11EdgeS002G028082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_979e926aad74e70a : q11EdgeS002G028082P04AtanH4 = N3.frac (822024771288684787858847) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanH4_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 4 2 = q11EdgeS002G028082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH4 = N3.frac (822024771288684787858847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_979e926aad74e70a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1012414410708085527961 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1012414410708085527961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH5) = N3.frac (-1012414410708085527961) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1012414410708085527961 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822024771288684787858847 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH5)) = N3.frac (822024771288684787858847) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822024771288684787858847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822024771288684787858847 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH5)) = q11EdgeS002G028082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 4 1 q11EdgeS002G028082P04AtanH5 q11EdgeS002G028082P04AtanH4 q11EdgeS002G028082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afa45899f7127e6f : q11EdgeS002G028082P04AtanH3 = N3.frac (559364478240678334745623835164008797282389616335) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanH3_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 3 3 = q11EdgeS002G028082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH3 = N3.frac (559364478240678334745623835164008797282389616335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_afa45899f7127e6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH4 = N3.frac (822024771288684787858847) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_979e926aad74e70a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1012414410708085527961 : Int) * (822024771288684787858847 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-832229724411682593351058391141610960739720967 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH4) = N3.frac (-832229724411682593351058391141610960739720967) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-832229724411682593351058391141610960739720967 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (559364478240678334745623835164008797282389616335 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH4)) = N3.frac (559364478240678334745623835164008797282389616335) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (559364478240678334745623835164008797282389616335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (559364478240678334745623835164008797282389616335 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH4)) = q11EdgeS002G028082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 3 2 q11EdgeS002G028082P04AtanH4 q11EdgeS002G028082P04AtanH3 q11EdgeS002G028082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72705de75ebbaf5a : q11EdgeS002G028082P04AtanH2 = N3.frac (42300049336045847658917585276235783155832756127403641909467923845584619) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanH2_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 2 4 = q11EdgeS002G028082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH2 = N3.frac (42300049336045847658917585276235783155832756127403641909467923845584619) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_72705de75ebbaf5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH3 = N3.frac (559364478240678334745623835164008797282389616335) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_afa45899f7127e6f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1012414410708085527961 : Int) * (559364478240678334745623835164008797282389616335 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-80901236944153155166993324320662366241696127580124980120038957834705 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH3) = N3.frac (-80901236944153155166993324320662366241696127580124980120038957834705) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-80901236944153155166993324320662366241696127580124980120038957834705 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42300049336045847658917585276235783155832756127403641909467923845584619 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH3)) = N3.frac (42300049336045847658917585276235783155832756127403641909467923845584619) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42300049336045847658917585276235783155832756127403641909467923845584619 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42300049336045847658917585276235783155832756127403641909467923845584619 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH3)) = q11EdgeS002G028082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 2 3 q11EdgeS002G028082P04AtanH3 q11EdgeS002G028082P04AtanH2 q11EdgeS002G028082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c86e0c8a7d582c36 : q11EdgeS002G028082P04AtanH1 = N3.frac (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanH1_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 1 5 = q11EdgeS002G028082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH1 = N3.frac (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c86e0c8a7d582c36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH2 = N3.frac (42300049336045847658917585276235783155832756127403641909467923845584619) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_72705de75ebbaf5a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1012414410708085527961 : Int) * (42300049336045847658917585276235783155832756127403641909467923845584619 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-42825179521475801357443299883731371644711012396017390814715607095672264170755116383316031859 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH2) = N3.frac (-42825179521475801357443299883731371644711012396017390814715607095672264170755116383316031859) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-42825179521475801357443299883731371644711012396017390814715607095672264170755116383316031859 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH2)) = N3.frac (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH2)) = q11EdgeS002G028082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 1 4 q11EdgeS002G028082P04AtanH2 q11EdgeS002G028082P04AtanH1 q11EdgeS002G028082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f115262ced145b89 : q11EdgeS002G028082P04AtanH0 = N3.frac (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanH0_exact : hsum (-q11EdgeS002G028082P04AtanDown ^ 2) 0 6 = q11EdgeS002G028082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge8 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (-1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P04AtanH0 = N3.frac (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f115262ced145b89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P04AtanH1 = N3.frac (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_c86e0c8a7d582c36
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1012414410708085527961 : Int) * (5334949798001567466391253317517026973531165546882054310864695179199894367204453787940853040781 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-5401180055900976849925065758759755257088177397918815683473709683784409032234709139647799510243727314632126648777541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH1) = N3.frac (-5401180055900976849925065758759755257088177397918815683473709683784409032234709139647799510243727314632126648777541) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-5401180055900976849925065758759755257088177397918815683473709683784409032234709139647799510243727314632126648777541 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH1)) = N3.frac (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P04AtanDown ^ 2)) * q11EdgeS002G028082P04AtanH1)) = q11EdgeS002G028082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P04AtanDown ^ 2) 0 5 q11EdgeS002G028082P04AtanH1 q11EdgeS002G028082P04AtanH0 q11EdgeS002G028082P04AtanH1_exact hBridge33
theorem q11EdgeS002G028082P04AtanP0_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d6f66fd638432fed : q11EdgeS002G028082P04AtanP1 = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP1_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP1 = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d6f66fd638432fed
  have hBridge2 : q11EdgeS002G028082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP0 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1012414410708085527961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1012414410708085527961 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP0 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 0 q11EdgeS002G028082P04AtanP0 q11EdgeS002G028082P04AtanP1 q11EdgeS002G028082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6acd516216a7b69d : q11EdgeS002G028082P04AtanP2 = N3.frac (1024982939009400084541733750927808112817521) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP2_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP2 = N3.frac (1024982939009400084541733750927808112817521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6acd516216a7b69d
  have hBridge2 : q11EdgeS002G028082P04AtanP1 = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d6f66fd638432fed
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1012414410708085527961 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1024982939009400084541733750927808112817521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP1 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1024982939009400084541733750927808112817521) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1024982939009400084541733750927808112817521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1024982939009400084541733750927808112817521 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP1 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 1 q11EdgeS002G028082P04AtanP1 q11EdgeS002G028082P04AtanP2 q11EdgeS002G028082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f054de33a7e75e45 : q11EdgeS002G028082P04AtanP3 = N3.frac (1037707498183043356564758017027275380895373842038503408536204681) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP3_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP3 = N3.frac (1037707498183043356564758017027275380895373842038503408536204681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f054de33a7e75e45
  have hBridge2 : q11EdgeS002G028082P04AtanP2 = N3.frac (1024982939009400084541733750927808112817521) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6acd516216a7b69d
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1024982939009400084541733750927808112817521 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1037707498183043356564758017027275380895373842038503408536204681 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP2 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1037707498183043356564758017027275380895373842038503408536204681) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1037707498183043356564758017027275380895373842038503408536204681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1037707498183043356564758017027275380895373842038503408536204681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP2 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 2 q11EdgeS002G028082P04AtanP2 q11EdgeS002G028082P04AtanP3 q11EdgeS002G028082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8e866549e73fe9b7 : q11EdgeS002G028082P04AtanP4 = N3.frac (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP4_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP4 = N3.frac (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8e866549e73fe9b7
  have hBridge2 : q11EdgeS002G028082P04AtanP3 = N3.frac (1037707498183043356564758017027275380895373842038503408536204681) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f054de33a7e75e45
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1037707498183043356564758017027275380895373842038503408536204681 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP3 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP3 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 3 q11EdgeS002G028082P04AtanP3 q11EdgeS002G028082P04AtanP4 q11EdgeS002G028082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_076cfa416fa4514f : q11EdgeS002G028082P04AtanP5 = N3.frac (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP5_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP5 = N3.frac (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_076cfa416fa4514f
  have hBridge2 : q11EdgeS002G028082P04AtanP4 = N3.frac (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8e866549e73fe9b7
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1050590025260347573560957817952349214429680895835482785478473328277509775729044585441 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP4 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP4 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 4 q11EdgeS002G028082P04AtanP4 q11EdgeS002G028082P04AtanP5 q11EdgeS002G028082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aeb7290b3746705d : q11EdgeS002G028082P04AtanP6 = N3.frac (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanP6_exact : (q11EdgeS002G028082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P04AtanP6 = N3.frac (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aeb7290b3746705d
  have hBridge2 : q11EdgeS002G028082P04AtanP5 = N3.frac (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_076cfa416fa4514f
  have hBridge3 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31818460219 : Int) * (31818460219 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1012414410708085527961 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P04AtanDown ^ 2) = (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanDown) := pow_two q11EdgeS002G028082P04AtanDown
  have hBridge10 : (q11EdgeS002G028082P04AtanDown ^ 2) = N3.frac (1012414410708085527961) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1063632481319747477788682246400391139382428588085235957961768416701663066517590374102383843774098859015801 : Int) * (1012414410708085527961 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P04AtanP5 * (q11EdgeS002G028082P04AtanDown ^ 2)) = N3.frac (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P04AtanP5 * (q11EdgeS002G028082P04AtanDown ^ 2)) = q11EdgeS002G028082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P04AtanDown ^ 2) 5 q11EdgeS002G028082P04AtanP5 q11EdgeS002G028082P04AtanP6 q11EdgeS002G028082P04AtanP5_exact hBridge19
def q11EdgeS002G028082P04AtanSeries : QI := ⟨((2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Rat) / (495 * 2 ^ 494)), ((2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Rat) / (495 * 2 ^ 494))⟩
def q11EdgeS002G028082P04AtanShifted : QI := ⟨((2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Rat) / (495 * 2 ^ 494)), ((2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Rat) / (495 * 2 ^ 494))⟩
def q11EdgeS002G028082P04AtanPositive : QI := ⟨((702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Rat) / (9441375732421875 * 2 ^ 494)), ((702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Rat) / (9441375732421875 * 2 ^ 494))⟩
def q11EdgeS002G028082P04AtanValue : QI := ⟨((1600398914075 : Rat) / 1099511627776), ((1600398914077 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fa3b28538a76132d : q11EdgeS002G028082P04AtanSeries.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d5e10d2ef237572 : q11EdgeS002G028082P04AtanSeries.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanSeries_exact : atser q11EdgeS002G028082P04AtanRatio = q11EdgeS002G028082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P04AtanRatio q11EdgeS002G028082P04AtanDown q11EdgeS002G028082P04AtanUp q11EdgeS002G028082P04AtanH0 q11EdgeS002G028082P04AtanP6 q11EdgeS002G028082P04AtanSeries
    q11EdgeS002G028082P04AtanDown_exact q11EdgeS002G028082P04AtanUp_exact q11EdgeS002G028082P04AtanH0_exact q11EdgeS002G028082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04AtanDown = N3.frac (31818460219) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G028082P04AtanUp = N3.frac (127273840877) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P04AtanH0 = N3.frac (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f115262ced145b89
  have hBridge7 : q11EdgeS002G028082P04AtanP6 = N3.frac (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_aeb7290b3746705d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (31818460219 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31818460219 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (31818460219 : Int) * (1213598386645053223779957737339433296837566256282105940606176617510067608273460244150981062750258350322822926801339579 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (38614831987308206873980290075036009255430120430288946712721207449932065025849570051996018374941438051719307104209572310321707801 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) = N3.frac (38614831987308206873980290075036009255430120430288946712721207449932065025849570051996018374941438051719307104209572310321707801) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31818460219 : Int) * (1076836851785310931166178704032123808379977655099960478371362671514268750300609155900386460527904435119614683495621155926311761 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (34263290530884114991856904372491106295021097854906994949531413072398324722314776718483615721033341008287126313413697610536146862770335659 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) = N3.frac (34263290530884114991856904372491106295021097854906994949531413072398324722314776718483615721033341008287126313413697610536146862770335659) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34263290530884114991856904372491106295021097854906994949531413072398324722314776718483615721033341008287126313413697610536146862770335659 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2635637733144931922450531105576238945770853681146691919194724082492178824793444362960278132387180077560548177954899816195088220213102743 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat)) = N3.frac (2635637733144931922450531105576238945770853681146691919194724082492178824793444362960278132387180077560548177954899816195088220213102743) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((38614831987308206873980290075036009255430120430288946712721207449932065025849570051996018374941438051719307104209572310321707801 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (2635637733144931922450531105576238945770853681146691919194724082492178824793444362960278132387180077560548177954899816195088220213102743 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) - ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat))) = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((38614831987308206873980290075036009255430120430288946712721207449932065025849570051996018374941438051719307104209572310321707801 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (2635637733144931922450531105576238945770853681146691919194724082492178824793444362960278132387180077560548177954899816195088220213102743 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (2917654213097415510448215568593204701781768003991012579951885366214226480094174286082184938689223017664903300332900441086774395559717562094738529737721 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) + ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat))) = N3.frac (2917654213097415510448215568593204701781768003991012579951885366214226480094174286082184938689223017664903300332900441086774395559717562094738529737721) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((127273840877 : Int) * 274877906944 - (31818460219 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G028082P04AtanUp - q11EdgeS002G028082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((2917654213097415510448215568593204701781768003991012579951885366214226480094174286082184938689223017664903300332900441086774395559717562094738529737721 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 494 : Nat) : Int)) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * ((495 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) + ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P04AtanUp - q11EdgeS002G028082P04AtanDown)) = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082P04AtanSeries.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa3b28538a76132d
  have hBridge52 : q11EdgeS002G028082P04AtanSeries.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d5e10d2ef237572
  have hInt53 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) - ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat))) = q11EdgeS002G028082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanH0) + ((q11EdgeS002G028082P04AtanDown * q11EdgeS002G028082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P04AtanUp - q11EdgeS002G028082P04AtanDown)) = q11EdgeS002G028082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7c128348fd1ad31 : q11EdgeS002G028082P04AtanShifted.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_986549a1ae1b0232 : q11EdgeS002G028082P04AtanShifted.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanShifted_exact : atanS q11EdgeS002G028082P04AtanReduced = q11EdgeS002G028082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P04AtanReduced q11EdgeS002G028082P04AtanRatio q11EdgeS002G028082P04AtanIndex q11EdgeS002G028082P04AtanSeries q11EdgeS002G028082P04AtanShifted
    q11EdgeS002G028082P04AtanIndex_exact q11EdgeS002G028082P04AtanRatio_exact q11EdgeS002G028082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04AtanSeries.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fa3b28538a76132d
  have hBridge5 : q11EdgeS002G028082P04AtanSeries.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d5e10d2ef237572
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 494 : Nat) : Int) + (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * 1) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * 1 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082P04AtanSeries.lo) = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 494 : Nat) : Int) + (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * 1) * (((495 * 2 ^ 494 : Nat) : Int) : Int) = (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * 1 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082P04AtanSeries.hi) = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082P04AtanShifted.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7c128348fd1ad31
  have hBridge17 : q11EdgeS002G028082P04AtanShifted.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_986549a1ae1b0232
  have hInt18 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082P04AtanSeries.lo) = q11EdgeS002G028082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * ((495 * 2 ^ 494 : Nat) : Int) = (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082P04AtanSeries.hi) = q11EdgeS002G028082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c0876bb5cc8fb6cf : q11EdgeS002G028082P04AtanPositive.lo = N3.frac (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4d3281ccd7f3199 : q11EdgeS002G028082P04AtanPositive.hi = N3.frac (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P04AtanPositive_exact : atanP q11EdgeS002G028082P04AtanMagnitude = q11EdgeS002G028082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P04AtanMagnitude q11EdgeS002G028082P04AtanReduced q11EdgeS002G028082P04AtanShifted q11EdgeS002G028082P04AtanPositive
    q11EdgeS002G028082P04AtanReduced_exact q11EdgeS002G028082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04AtanMagnitude = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (128916948334022165731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113994181940272165730 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P04AtanShifted.lo = N3.frac (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a7c128348fd1ad31
  have hBridge24 : q11EdgeS002G028082P04AtanShifted.hi = N3.frac (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801) (((495 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_986549a1ae1b0232
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 494 : Nat) : Int) - (2917654213120441761233900394885807280015659987639335938258459602363944089604216938729617384900196750151515330089865397771260908076651938274333042039801 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) = (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Int) * 100000000000000000000 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P04AtanShifted.hi) = N3.frac (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 494 : Nat) : Int) - (2917654213094806229092402085989978675987247527434699434807550141214223703252507029045639428769892342313839992056115498390599044741684424756727558022151 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) = (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Int) * 200000000000000000000 * ((495 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P04AtanShifted.lo) = N3.frac (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P04AtanPositive.lo = N3.frac (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c0876bb5cc8fb6cf
  have hBridge46 : q11EdgeS002G028082P04AtanPositive.hi = N3.frac (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4d3281ccd7f3199
  have hInt47 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) = (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P04AtanShifted.hi) = q11EdgeS002G028082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) = (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P04AtanShifted.lo) = q11EdgeS002G028082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P04AtanValue_exact : atanI q11EdgeS002G028082P04AtanArgument = q11EdgeS002G028082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P04AtanArgument q11EdgeS002G028082P04AtanMagnitude q11EdgeS002G028082P04AtanPositive q11EdgeS002G028082P04AtanValue
    q11EdgeS002G028082P04AtanMagnitude_exact q11EdgeS002G028082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04AtanArgument = N3.frac (128916948334022165731) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (128916948334022165731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128916948334022165731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P04AtanPositive.lo = N3.frac (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c0876bb5cc8fb6cf
  have hBridge10 : q11EdgeS002G028082P04AtanPositive.hi = N3.frac (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501) (((9441375732421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4d3281ccd7f3199
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1600398914075 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) ≤ (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297010565238363088885666669760577331819657429119919208459399169712777057262567554013348822741513062639851095778711534920088748819506949972686078077487747014242336768 rfl
  have hInt13 : (702880606701713068414204233226013193322024254914521427843795224017358616040277144001489051840266446628362081134499936534423319278047962717830879619312641441936182443 : Int) * 1099511627776 < ((1600398914075 : Int)+1) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185884913638641959406174151723053081100828846073568516439126672479272633586114940349011027576120851648934632629131052059050859918382956660630683522512252985757663231 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P04AtanPositive.lo) = N3.frac (1600398914075) 1099511627776 := root129_rdn_cert (1600398914075 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1600398914077 : Int)-1) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) < (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 351731164032178625697507559946536345974667212018162698728751293092603937406531724151352768886615364469658935913033136028411287235394072321962065326881609517446987775 rfl
  have hInt17 : (702880606702202027388433787618075613507262688380701109896703881382662457297515705022522732380125101254060205040357322631529896375420265739045651988900261446294172501 : Int) * 1099511627776 ≤ (1600398914077 : Int) * ((9441375732421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131164314844826422594333261537094066945819063175325026169774549099445753442150770211007081431018549819126792494809450950728321502495834311354696273118390482553012224 rfl
  have hBridge18 : (rup q11EdgeS002G028082P04AtanPositive.hi) = N3.frac (1600398914077) 1099511627776 := root129_rup_cert (1600398914077 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P04AtanValue.lo = N3.frac (1600398914075) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082P04AtanValue.hi = N3.frac (1600398914077) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600398914075 : Int) * 1099511627776 = (1600398914075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P04AtanPositive.lo) = q11EdgeS002G028082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600398914077 : Int) * 1099511627776 = (1600398914077 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P04AtanPositive.hi) = q11EdgeS002G028082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P04 : EV := ⟨⟨((-596276938905 : Rat) / 1099511627776), ((-596276937305 : Rat) / 1099511627776)⟩, ⟨((1100787207081 : Rat) / 2199023255552), ((1100787209031 : Rat) / 2199023255552)⟩, ⟨((1600398914075 : Rat) / 1099511627776), ((1600398914077 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082P04AtU_exact : edge q11EdgeS002G028082P04U q11EdgeS002G028082Y = q11EdgeS002G028082P04 := by
  refine q11Edge082_exact q11EdgeS002G028082P04U q11EdgeS002G028082Y q11EdgeS002G028082P04LogArgument q11EdgeS002G028082P04AtanArgument q11EdgeS002G028082P04LogValue q11EdgeS002G028082P04AtanValue q11EdgeS002G028082P04
    q11EdgeS002G028082P04LogArgument_exact q11EdgeS002G028082P04AtanArgument_exact q11EdgeS002G028082P04LogValue_exact q11EdgeS002G028082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P04U = N3.frac (128916948334022165731) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (128916948334022165731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128916948334022165731 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P04LogValue.lo = N3.frac (1100787207081) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082P04LogValue.hi = N3.frac (1100787209031) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1100787207081 : Int) * (2199023255552 : Int) = (1100787207081 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) = N3.frac (1100787207081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1100787209031 : Int) * (2199023255552 : Int) = (1100787209031 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) = N3.frac (1100787209031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P04AtanValue.lo = N3.frac (1600398914075) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082P04AtanValue.hi = N3.frac (1600398914077) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1100787207081 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098236048471 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1098236048471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (128916948334022165731 : Int) * (-1098236048471 : Int) * (172993965937384574974102077440000 : Int) = (-141581239919296569902138911147301 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) - (1 : Rat))) = N3.frac (-141581239919296569902138911147301) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1600398914075 : Int) * (1081212287108653593588137984 : Int) = (298529739144405048337890625 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.lo) = N3.frac (298529739144405048337890625) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-141581239919296569902138911147301 : Int) * 1081212287108653593588137984 + (298529739144405048337890625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-93816481656191762168076411147301 : Int) * 172993965937384574974102077440000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.lo)) = N3.frac (-93816481656191762168076411147301) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1100787209031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1098236046521 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1098236046521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (128916948334022165731 : Int) * (-1098236046521 : Int) * (172993965937384574974102077440000 : Int) = (-141581239667908520650795687971851 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141581239667908520650795687971851) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1600398914077 : Int) * (1081212287108653593588137984 : Int) = (298529739144778117497734375 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.hi) = N3.frac (298529739144778117497734375) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-141581239667908520650795687971851 : Int) * 1081212287108653593588137984 + (298529739144778117497734375 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-93816481404744021851158187971851 : Int) * 172993965937384574974102077440000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.hi)) = N3.frac (-93816481404744021851158187971851) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-596276938905 : Int) * 172993965937384574974102077440000 ≤ (-93816481656191762168076411147301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162864456698506663607304584167424 rfl
  have hInt80 : (-93816481656191762168076411147301 : Int) * 1099511627776 < ((-596276938905 : Int)+1) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10129509238877911366797493272575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.lo))) = N3.frac (-596276938905) 1099511627776 := root129_rdn_cert (-596276938905 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-596276937305 : Int)-1) * 172993965937384574974102077440000 < (-93816481404744021851158187971851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15227179272268955534759898906623 rfl
  have hInt84 : (-93816481404744021851158187971851 : Int) * 1099511627776 ≤ (-596276937305 : Int) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157766786665115619439342178533376 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.hi))) = N3.frac (-596276937305) 1099511627776 := root129_rup_cert (-596276937305 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P04.g.lo = N3.frac (-596276938905) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-596276938905 : Int) * 1099511627776 = (-596276938905 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.lo))) = q11EdgeS002G028082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P04.g.hi = N3.frac (-596276937305) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-596276937305 : Int) * 1099511627776 = (-596276937305 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P04AtanValue.hi))) = q11EdgeS002G028082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P04.l.lo = N3.frac (1100787207081) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1100787207081 : Int) * 2199023255552 = (1100787207081 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.lo) = q11EdgeS002G028082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P04.l.hi = N3.frac (1100787209031) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1100787209031 : Int) * 2199023255552 = (1100787209031 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P04LogValue.hi) = q11EdgeS002G028082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P04.a.lo = N3.frac (1600398914075) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1600398914075 : Int) * 1099511627776 = (1600398914075 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082P04AtanValue.lo = q11EdgeS002G028082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P04.a.hi = N3.frac (1600398914077) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1600398914077 : Int) * 1099511627776 = (1600398914077 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082P04AtanValue.hi = q11EdgeS002G028082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P04_exact : edge (q11EdgeS002G028082X - pinnedEdge 4) q11EdgeS002G028082Y = q11EdgeS002G028082P04 := by
  rw [q11EdgeS002G028082P04U_exact]
  exact q11EdgeS002G028082P04AtU_exact

end Li2Lean.P0.Q11Data
end
