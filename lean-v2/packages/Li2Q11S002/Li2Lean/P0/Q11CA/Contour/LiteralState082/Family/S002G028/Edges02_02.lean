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
def q11EdgeS002G028082P02U : Rat := ((148584085266364376981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082P02LogArgument : Rat := ((22299919351284673911622938594476282674361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082P02AtanArgument : Rat := ((148584085266364376981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082P02U_exact : q11EdgeS002G028082X - pinnedEdge 2 = q11EdgeS002G028082P02U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (16 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (148584085266364376981 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 2) = N3.frac (148584085266364376981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P02U = N3.frac (148584085266364376981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148584085266364376981 : Int) * 78668547729368845000 = (148584085266364376981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 2) = q11EdgeS002G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P02LogArgument_exact : q11EdgeS002G028082P02U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P02LogArgument := by
  have hBridge1 : q11EdgeS002G028082P02U = N3.frac (148584085266364376981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148584085266364376981 : Int) * (148584085266364376981 : Int) * (6188740401847984058415342056634025000000 : Int) = (22077230394442239531583876094476282674361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082P02U * q11EdgeS002G028082P02U) = N3.frac (22077230394442239531583876094476282674361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02U ^ 2) = (q11EdgeS002G028082P02U * q11EdgeS002G028082P02U) := pow_two q11EdgeS002G028082P02U
  have hBridge8 : (q11EdgeS002G028082P02U ^ 2) = N3.frac (22077230394442239531583876094476282674361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((22077230394442239531583876094476282674361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P02U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P02LogArgument = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 = (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P02U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P02AtanArgument_exact : q11EdgeS002G028082P02U / q11EdgeS002G028082Y = q11EdgeS002G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P02U = N3.frac (148584085266364376981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148584085266364376981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (148584085266364376981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P02U / q11EdgeS002G028082Y) = N3.frac (148584085266364376981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P02AtanArgument = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148584085266364376981 : Int) * 14922766393750000000 = (148584085266364376981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P02U / q11EdgeS002G028082Y) = q11EdgeS002G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P02LogK : Int := 2
def q11EdgeS002G028082P02LogDown : Rat := ((123808617713 : Rat) / 137438953472)
def q11EdgeS002G028082P02LogUp : Rat := ((990468941705 : Rat) / 1099511627776)
def q11EdgeS002G028082P02LogY : Rat := ((-13630335759 : Rat) / 261247571185)
theorem q11EdgeS002G028082P02LogK_exact : logRed q11EdgeS002G028082P02LogArgument = q11EdgeS002G028082P02LogK := by
  have hBridge1 : q11EdgeS002G028082P02LogArgument = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (94060452050798228396595865860246439241 : Int) * 22299919351284673911622938594476282674361 + (-338928498964319967630793556789821378599 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P02LogArgument.num = (22299919351284673911622938594476282674361 : Int) ∧ q11EdgeS002G028082P02LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (94060452050798228396595865860246439241) (-338928498964319967630793556789821378599) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22299919351284673911622938594476282674361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22299919351284673911622938594476282674361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22299919351284673911622938594476282674361 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (22299919351284673911622938594476282674361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P02LogArgument / pow2z (2 : Int)) = N3.frac (22299919351284673911622938594476282674361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24754961607391936233661368226536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24754961607391936233661368226536099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22299919351284673911622938594476282674361 : Int) * 3 ≤ (4 : Int) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32120088375713723199776657122715551976917 rfl
  have hBridge42 : (q11EdgeS002G028082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24754961607391936233661368226536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24754961607391936233661368226536099999999 rfl
  have hInt45 : (2 : Int) * 24754961607391936233661368226536100000000 ≤ (22299919351284673911622938594476282674361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17389834839070149267546079330356648023083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22299919351284673911622938594476282674361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G028082P02LogDown_exact : rdn (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK) = q11EdgeS002G028082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogArgument = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22299919351284673911622938594476282674361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK) = N3.frac (22299919351284673911622938594476282674361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (990468941704 : Int) * 24754961607391936233661368226536100000000 ≤ (22299919351284673911622938594476282674361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7891944431871331507248828760655250651136 rfl
  have hInt18 : (22299919351284673911622938594476282674361 : Int) * 1099511627776 < ((990468941704 : Int)+1) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16863017175520604726412539465880849348863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK)) = N3.frac (990468941704) 1099511627776 := root129_rdn_cert (990468941704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P02LogDown = N3.frac (123808617713) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990468941704 : Int) * 137438953472 = (123808617713 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK)) = q11EdgeS002G028082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P02LogUp_exact : rup (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK) = q11EdgeS002G028082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogArgument = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22299919351284673911622938594476282674361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (22299919351284673911622938594476282674361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK) = N3.frac (22299919351284673911622938594476282674361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((990468941705 : Int)-1) * 24754961607391936233661368226536100000000 < (22299919351284673911622938594476282674361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7891944431871331507248828760655250651135 rfl
  have hInt18 : (22299919351284673911622938594476282674361 : Int) * 1099511627776 ≤ (990468941705 : Int) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16863017175520604726412539465880849348864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK)) = N3.frac (990468941705) 1099511627776 := root129_rup_cert (990468941705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P02LogUp = N3.frac (990468941705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (990468941705 : Int) * 1099511627776 = (990468941705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P02LogArgument / pow2z q11EdgeS002G028082P02LogK)) = q11EdgeS002G028082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P02LogY_exact : logCoordinate q11EdgeS002G028082P02LogDown = q11EdgeS002G028082P02LogY := by
  have hBridge1 : q11EdgeS002G028082P02LogDown = N3.frac (123808617713) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((123808617713 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-13630335759 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P02LogDown - (1 : Rat)) = N3.frac (-13630335759) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((123808617713 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (261247571185 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P02LogDown + (1 : Rat)) = N3.frac (261247571185) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13630335759 : Int) * 137438953472 * (261247571185 : Int) = (-13630335759 : Int) * 137438953472 * (261247571185 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P02LogDown - (1 : Rat)) / (q11EdgeS002G028082P02LogDown + (1 : Rat))) = N3.frac (-13630335759) (261247571185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P02LogDown = ((q11EdgeS002G028082P02LogDown - (1 : Rat)) / (q11EdgeS002G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P02LogDown = N3.frac (-13630335759) (261247571185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt23 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13630335759 : Int) * 261247571185 = (-13630335759 : Int) * 261247571185 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P02LogDown = q11EdgeS002G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P02LogH0 : Rat := ((114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732 : Rat) / 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125)
def q11EdgeS002G028082P02LogH1 : Rat := ((1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541 : Rat) / 5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375)
def q11EdgeS002G028082P02LogH2 : Rat := ((4905459457156830331528497729388851386762265422314011702486976953740512 : Rat) / 24479598710398749269761153206312179641613638810427158362740869317078125)
def q11EdgeS002G028082P02LogH3 : Rat := ((51347853770581014516750338102405355255912484727 : Rat) / 358673896813503587716753018005815102893869498125)
def q11EdgeS002G028082P02LogH4 : Rat := ((752425302426805732301204 : Rat) / 6756779051556102588118275)
def q11EdgeS002G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P02LogP1 : Rat := ((185786052903074106081 : Rat) / 68250293450061642304225)
def q11EdgeS002G028082P02LogP2 : Rat := ((34516457453303850479979205497997241178561 : Rat) / 4658102556019527113204584649426170167452850625)
def q11EdgeS002G028082P02LogP3 : Rat := ((6412676390446215696798886203852105138029134244305137976929441 : Rat) / 317916866368814925581313678004054281059917387148404654061569731390625)
def q11EdgeS002G028082P02LogP4 : Rat := ((1191385835125734931537644074906914497263531298483142593859195869467851732286030721 : Rat) / 21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625)
def q11EdgeS002G028082P02LogP5 : Rat := ((221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401 : Rat) / 1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625)
def q11EdgeS002G028082P02LogP6 : Rat := ((41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481 : Rat) / 101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625)
theorem q11EdgeS002G028082P02LogH6_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 6 0 = q11EdgeS002G028082P02LogH6 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P02LogH5_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 5 1 = q11EdgeS002G028082P02LogH5 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68250293450061642304225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH6)) = q11EdgeS002G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 5 0 q11EdgeS002G028082P02LogH6 q11EdgeS002G028082P02LogH5 q11EdgeS002G028082P02LogH6_exact hBridge32
theorem q11EdgeS002G028082P02LogH4_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 4 2 = q11EdgeS002G028082P02LogH4 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH4 = N3.frac (752425302426805732301204) (6756779051556102588118275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (750753227950678065346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (1 : Int) * (750753227950678065346475 : Int) = (185786052903074106081 : Int) * 68250293450061642304225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH5) = N3.frac (185786052903074106081) (750753227950678065346475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (750753227950678065346475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6756779051556102588118275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 750753227950678065346475 + (185786052903074106081 : Int) * 9) * (6756779051556102588118275 : Int) = (752425302426805732301204 : Int) * 9 * 750753227950678065346475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH5)) = N3.frac (752425302426805732301204) (6756779051556102588118275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6756779051556102588118275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6756779051556102588118275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (752425302426805732301204 : Int) * 6756779051556102588118275 = (752425302426805732301204 : Int) * 6756779051556102588118275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH5)) = q11EdgeS002G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 4 1 q11EdgeS002G028082P02LogH5 q11EdgeS002G028082P02LogH4 q11EdgeS002G028082P02LogH5_exact hBridge32
theorem q11EdgeS002G028082P02LogH3_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 3 3 = q11EdgeS002G028082P02LogH3 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH3 = N3.frac (51347853770581014516750338102405355255912484727) (358673896813503587716753018005815102893869498125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH4 = N3.frac (752425302426805732301204) (6756779051556102588118275) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6756779051556102588118275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51239128116214798245250431143687871841981356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (752425302426805732301204 : Int) * (51239128116214798245250431143687871841981356875 : Int) = (15532236338030895928558136959640487704446836 : Int) * 68250293450061642304225 * 6756779051556102588118275 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH4) = N3.frac (15532236338030895928558136959640487704446836) (51239128116214798245250431143687871841981356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51239128116214798245250431143687871841981356875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358673896813503587716753018005815102893869498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51239128116214798245250431143687871841981356875 + (15532236338030895928558136959640487704446836 : Int) * 7) * (358673896813503587716753018005815102893869498125 : Int) = (51347853770581014516750338102405355255912484727 : Int) * 7 * 51239128116214798245250431143687871841981356875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH4)) = N3.frac (51347853770581014516750338102405355255912484727) (358673896813503587716753018005815102893869498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358673896813503587716753018005815102893869498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358673896813503587716753018005815102893869498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51347853770581014516750338102405355255912484727 : Int) * 358673896813503587716753018005815102893869498125 = (51347853770581014516750338102405355255912484727 : Int) * 358673896813503587716753018005815102893869498125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH4)) = q11EdgeS002G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 3 2 q11EdgeS002G028082P02LogH4 q11EdgeS002G028082P02LogH3 q11EdgeS002G028082P02LogH4_exact hBridge32
theorem q11EdgeS002G028082P02LogH2_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 2 4 = q11EdgeS002G028082P02LogH2 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH2 = N3.frac (4905459457156830331528497729388851386762265422314011702486976953740512) (24479598710398749269761153206312179641613638810427158362740869317078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH3 = N3.frac (51347853770581014516750338102405355255912484727) (358673896813503587716753018005815102893869498125) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358673896813503587716753018005815102893869498125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (51347853770581014516750338102405355255912484727 : Int) * (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) = (9539715077080477576267088126415458439537660228580029938803090324887 : Int) * 68250293450061642304225 * 358673896813503587716753018005815102893869498125 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH3) = N3.frac (9539715077080477576267088126415458439537660228580029938803090324887) (24479598710398749269761153206312179641613638810427158362740869317078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24479598710398749269761153206312179641613638810427158362740869317078125 + (9539715077080477576267088126415458439537660228580029938803090324887 : Int) * 5) * (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) = (4905459457156830331528497729388851386762265422314011702486976953740512 : Int) * 5 * 24479598710398749269761153206312179641613638810427158362740869317078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH3)) = N3.frac (4905459457156830331528497729388851386762265422314011702486976953740512) (24479598710398749269761153206312179641613638810427158362740869317078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4905459457156830331528497729388851386762265422314011702486976953740512 : Int) * 24479598710398749269761153206312179641613638810427158362740869317078125 = (4905459457156830331528497729388851386762265422314011702486976953740512 : Int) * 24479598710398749269761153206312179641613638810427158362740869317078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH3)) = q11EdgeS002G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 2 3 q11EdgeS002G028082P02LogH3 q11EdgeS002G028082P02LogH2 q11EdgeS002G028082P02LogH3_exact hBridge32
theorem q11EdgeS002G028082P02LogH1_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 1 5 = q11EdgeS002G028082P02LogH1 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH1 = N3.frac (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541) (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH2 = N3.frac (4905459457156830331528497729388851386762265422314011702486976953740512) (24479598710398749269761153206312179641613638810427158362740869317078125) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24479598710398749269761153206312179641613638810427158362740869317078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (4905459457156830331528497729388851386762265422314011702486976953740512 : Int) * (1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125 : Int) = (911365950221224066317022788102604029305961563935522981605536098354835993981885363635253472 : Int) * 68250293450061642304225 * 24479598710398749269761153206312179641613638810427158362740869317078125 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH2) = N3.frac (911365950221224066317022788102604029305961563935522981605536098354835993981885363635253472) (1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125 + (911365950221224066317022788102604029305961563935522981605536098354835993981885363635253472 : Int) * 3) * (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 : Int) = (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541 : Int) * 3 * 1670739795524465183045184235114760766448277009901753677500147495196681453397065547769342578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH2)) = N3.frac (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541) (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541 : Int) * 5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 = (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541 : Int) * 5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH2)) = q11EdgeS002G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 1 4 q11EdgeS002G028082P02LogH2 q11EdgeS002G028082P02LogH1 q11EdgeS002G028082P02LogH2_exact hBridge32
theorem q11EdgeS002G028082P02LogH0_exact : hsum (q11EdgeS002G028082P02LogY ^ 2) 0 6 = q11EdgeS002G028082P02LogH0 := by
  have hBridge1 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt2 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge6 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge8 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P02LogH0 = N3.frac (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732) (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P02LogH1 = N3.frac (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541) (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375) := rfl
  have hInt19 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (185786052903074106081 : Int) * (1673473893375128855244135303479068578536194894593560246444964103491745961379011203860248338541 : Int) * (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) = (103636036428835028438907531044994784683555031475054416916477451815651637558831007354418397172956418303526344922607 : Int) * 68250293450061642304225 * 5012219386573395549135552705344282299344831029705261032500442485590044360191196643308027734375 := rfl
  have hBridge23 : ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH1) = N3.frac (103636036428835028438907531044994784683555031475054416916477451815651637558831007354418397172956418303526344922607) (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 + (103636036428835028438907531044994784683555031475054416916477451815651637558831007354418397172956418303526344922607 : Int) * 1) * (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) = (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732 : Int) * 1 * 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH1)) = N3.frac (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732) (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732 : Int) * 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 = (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732 : Int) * 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P02LogY ^ 2) * q11EdgeS002G028082P02LogH1)) = q11EdgeS002G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 0 5 q11EdgeS002G028082P02LogH1 q11EdgeS002G028082P02LogH0 q11EdgeS002G028082P02LogH1_exact hBridge32
theorem q11EdgeS002G028082P02LogP0_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P02LogP0 := by
  have hBridge1 : q11EdgeS002G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P02LogP1_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P02LogP1 := by
  have hBridge1 : q11EdgeS002G028082P02LogP1 = N3.frac (185786052903074106081) (68250293450061642304225) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (185786052903074106081 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 1 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP0 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185786052903074106081 : Int) * 68250293450061642304225 = (185786052903074106081 : Int) * 68250293450061642304225 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP0 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 0 q11EdgeS002G028082P02LogP0 q11EdgeS002G028082P02LogP1 q11EdgeS002G028082P02LogP0_exact hBridge19
theorem q11EdgeS002G028082P02LogP2_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P02LogP2 := by
  have hBridge1 : q11EdgeS002G028082P02LogP2 = N3.frac (34516457453303850479979205497997241178561) (4658102556019527113204584649426170167452850625) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP1 = N3.frac (185786052903074106081) (68250293450061642304225) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4658102556019527113204584649426170167452850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185786052903074106081 : Int) * (185786052903074106081 : Int) * (4658102556019527113204584649426170167452850625 : Int) = (34516457453303850479979205497997241178561 : Int) * 68250293450061642304225 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP1 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (34516457453303850479979205497997241178561) (4658102556019527113204584649426170167452850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4658102556019527113204584649426170167452850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4658102556019527113204584649426170167452850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34516457453303850479979205497997241178561 : Int) * 4658102556019527113204584649426170167452850625 = (34516457453303850479979205497997241178561 : Int) * 4658102556019527113204584649426170167452850625 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP1 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 1 q11EdgeS002G028082P02LogP1 q11EdgeS002G028082P02LogP2 q11EdgeS002G028082P02LogP1_exact hBridge19
theorem q11EdgeS002G028082P02LogP3_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P02LogP3 := by
  have hBridge1 : q11EdgeS002G028082P02LogP3 = N3.frac (6412676390446215696798886203852105138029134244305137976929441) (317916866368814925581313678004054281059917387148404654061569731390625) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP2 = N3.frac (34516457453303850479979205497997241178561) (4658102556019527113204584649426170167452850625) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (4658102556019527113204584649426170167452850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317916866368814925581313678004054281059917387148404654061569731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34516457453303850479979205497997241178561 : Int) * (185786052903074106081 : Int) * (317916866368814925581313678004054281059917387148404654061569731390625 : Int) = (6412676390446215696798886203852105138029134244305137976929441 : Int) * 4658102556019527113204584649426170167452850625 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP2 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (6412676390446215696798886203852105138029134244305137976929441) (317916866368814925581313678004054281059917387148404654061569731390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317916866368814925581313678004054281059917387148404654061569731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317916866368814925581313678004054281059917387148404654061569731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6412676390446215696798886203852105138029134244305137976929441 : Int) * 317916866368814925581313678004054281059917387148404654061569731390625 = (6412676390446215696798886203852105138029134244305137976929441 : Int) * 317916866368814925581313678004054281059917387148404654061569731390625 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP2 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 2 q11EdgeS002G028082P02LogP2 q11EdgeS002G028082P02LogP3 q11EdgeS002G028082P02LogP2_exact hBridge19
theorem q11EdgeS002G028082P02LogP4_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P02LogP4 := by
  have hBridge1 : q11EdgeS002G028082P02LogP4 = N3.frac (1191385835125734931537644074906914497263531298483142593859195869467851732286030721) (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP3 = N3.frac (6412676390446215696798886203852105138029134244305137976929441) (317916866368814925581313678004054281059917387148404654061569731390625) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (317916866368814925581313678004054281059917387148404654061569731390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6412676390446215696798886203852105138029134244305137976929441 : Int) * (185786052903074106081 : Int) * (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 : Int) = (1191385835125734931537644074906914497263531298483142593859195869467851732286030721 : Int) * 317916866368814925581313678004054281059917387148404654061569731390625 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP3 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (1191385835125734931537644074906914497263531298483142593859195869467851732286030721) (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1191385835125734931537644074906914497263531298483142593859195869467851732286030721 : Int) * 21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 = (1191385835125734931537644074906914497263531298483142593859195869467851732286030721 : Int) * 21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP3 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 3 q11EdgeS002G028082P02LogP3 q11EdgeS002G028082P02LogP4 q11EdgeS002G028082P02LogP3_exact hBridge19
theorem q11EdgeS002G028082P02LogP5_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P02LogP5 := by
  have hBridge1 : q11EdgeS002G028082P02LogP5 = N3.frac (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401) (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP4 = N3.frac (1191385835125734931537644074906914497263531298483142593859195869467851732286030721) (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1191385835125734931537644074906914497263531298483142593859195869467851732286030721 : Int) * (185786052903074106081 : Int) * (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 : Int) = (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401 : Int) * 21697919422395651727859535520970919044782818310412385422079837599956901992169682438562890625 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP4 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401) (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401 : Int) * 1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 = (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401 : Int) * 1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP4 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 4 q11EdgeS002G028082P02LogP4 q11EdgeS002G028082P02LogP5 q11EdgeS002G028082P02LogP4_exact hBridge19
theorem q11EdgeS002G028082P02LogP6_exact : (q11EdgeS002G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P02LogP6 := by
  have hBridge1 : q11EdgeS002G028082P02LogP6 = N3.frac (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481) (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625) := rfl
  have hBridge2 : q11EdgeS002G028082P02LogP5 = N3.frac (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401) (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625) := rfl
  have hBridge3 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hInt4 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge8 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge10 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge9.trans hBridge8
  have hInt11 : (1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221342871792642914582607905594661569695464296425779699125168633680188464063950346706958011970778914401 : Int) * (185786052903074106081 : Int) * (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 : Int) = (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481 : Int) * 1480889367834295242180497688729089718119271924462814844456794366272798068700045565824718713569203439825701650390625 * 68250293450061642304225 := rfl
  have hBridge15 : (q11EdgeS002G028082P02LogP5 * (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481) (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481 : Int) * 101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 = (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481 : Int) * 101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 := rfl
  have hBridge19 : (q11EdgeS002G028082P02LogP5 * (q11EdgeS002G028082P02LogY ^ 2)) = q11EdgeS002G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02LogY ^ 2) 5 q11EdgeS002G028082P02LogP5 q11EdgeS002G028082P02LogP6 q11EdgeS002G028082P02LogP5_exact hBridge19
def q11EdgeS002G028082P02LogPositive : QI := ⟨((352352653247 : Rat) / 274877906944), ((704705306495 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P02LogPositive_exact : logPos q11EdgeS002G028082P02LogArgument q11EdgeS002G028082P02LogK = q11EdgeS002G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P02LogArgument q11EdgeS002G028082P02LogK q11EdgeS002G028082P02LogDown q11EdgeS002G028082P02LogUp q11EdgeS002G028082P02LogY q11EdgeS002G028082P02LogH0 q11EdgeS002G028082P02LogP6 q11EdgeS002G028082P02LogPositive
    q11EdgeS002G028082P02LogDown_exact q11EdgeS002G028082P02LogUp_exact q11EdgeS002G028082P02LogY_exact q11EdgeS002G028082P02LogH0_exact q11EdgeS002G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02LogDown = N3.frac (123808617713) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G028082P02LogUp = N3.frac (990468941705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P02LogY = N3.frac (-13630335759) (261247571185) := rfl
  have hBridge7 : q11EdgeS002G028082P02LogH0 = N3.frac (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732) (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125) := rfl
  have hBridge8 : q11EdgeS002G028082P02LogP6 = N3.frac (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481) (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (123808617713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123808617712 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (261247571185 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261247571184 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13630335759 : Int) * 1 < (0 : Int) * 261247571185 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13630335758 rfl
  have hBridge16 : q11EdgeS002G028082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082P02LogY) = N3.frac (13630335759) (261247571185) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13630335759) (261247571185))
  have hInt18 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13630335759 : Int) * (114132117359669568676337229563184903079867493215111797440089643654821102927462339575857759342001621284882553425000732 : Int) * (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) = (-1555659080497888786353185637258071134378467125751628211830418530073875531980009510246614910256901009235310194064015401980775588 : Int) * 261247571185 * 114028481323240733647898322032139908295183938183636743023173166203005451289903508568503340944828664866579027080078125 := rfl
  have hBridge22 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0) = N3.frac (-1555659080497888786353185637258071134378467125751628211830418530073875531980009510246614910256901009235310194064015401980775588) (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1555659080497888786353185637258071134378467125751628211830418530073875531980009510246614910256901009235310194064015401980775588 : Int) * (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) = (-3111318160995777572706371274516142268756934251503256423660837060147751063960019020493229820513802018470620388128030803961551176 : Int) * 1 * 29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) = N3.frac (-3111318160995777572706371274516142268756934251503256423660837060147751063960019020493229820513802018470620388128030803961551176) (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26404588253975473400299361247620657776878947358903713519863337709560809325289637288910757161228526464456368156192545959869200564395728317867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13630335759 : Int) * (41122418488586305827618340723547958884465789718359020217175539436575246943501556862877281743775882594719800067966692572481 : Int) * (26404588253975473400299361247620657776878947358903713519863337709560809325289637288910757161228526464456368156192545959869200564395728317867431640625 : Int) = (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 261247571185 * 101071133921766926685693394679514091103908638846944974401995559396767102714565423793801144123844561224820437965338115761013713496337890625 := rfl
  have hBridge32 : ((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) = N3.frac (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079) (26404588253975473400299361247620657776878947358903713519863337709560809325289637288910757161228526464456368156192545959869200564395728317867431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (261247571185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13630335759 : Int) * (-13630335759 : Int) * (68250293450061642304225 : Int) = (185786052903074106081 : Int) * 261247571185 * 261247571185 := rfl
  have hBridge37 : (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) = N3.frac (185786052903074106081) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082P02LogY ^ 2) = (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogY) := pow_two q11EdgeS002G028082P02LogY
  have hBridge39 : (q11EdgeS002G028082P02LogY ^ 2) = N3.frac (185786052903074106081) (68250293450061642304225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 68250293450061642304225 - (185786052903074106081 : Int) * 1) * (68250293450061642304225 : Int) = (68064507397158568198144 : Int) * 1 * 68250293450061642304225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2)) = N3.frac (68064507397158568198144) (68250293450061642304225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26404588253975473400299361247620657776878947358903713519863337709560809325289637288910757161228526464456368156192545959869200564395728317867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68250293450061642304225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26332711577960499492552173233185613816045608608615368987221377257806133507281861218387126982925515972526126608964936380982296484403111526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68064507397158568198144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 68250293450061642304225 * (26332711577960499492552173233185613816045608608615368987221377257806133507281861218387126982925515972526126608964936380982296484403111526400000000000 : Int) = (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 26404588253975473400299361247620657776878947358903713519863337709560809325289637288910757161228526464456368156192545959869200564395728317867431640625 * (68064507397158568198144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))) = N3.frac (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079) (26332711577960499492552173233185613816045608608615368987221377257806133507281861218387126982925515972526126608964936380982296484403111526400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26332711577960499492552173233185613816045608608615368987221377257806133507281861218387126982925515972526126608964936380982296484403111526400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * (13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 : Int) = (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 1 * 26332711577960499492552173233185613816045608608615368987221377257806133507281861218387126982925515972526126608964936380982296484403111526400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2)))) = N3.frac (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079) (13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G028082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G028082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((990468941705 : Int) * 137438953472 - (123808617713 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (990468941704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (123808617713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (990468941704 : Int) = (1 : Int) * 1099511627776 * (123808617713 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) / q11EdgeS002G028082P02LogDown) = N3.frac (1) (990468941704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3111318160995777572706371274516142268756934251503256423660837060147751063960019020493229820513802018470620388128030803961551176 : Int) * 13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 - (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125) * (18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000 : Int) = (-1925184890763736199243513501737180190893988741440210072416098663490040062253361098082349769935323716798000665534903498731467711488303175024950054741 : Int) * 29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 * 13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) = N3.frac (-1925184890763736199243513501737180190893988741440210072416098663490040062253361098082349769935323716798000665534903498731467711488303175024950054741) (18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1925184890763736199243513501737180190893988741440210072416098663490040062253361098082349769935323716798000665534903498731467711488303175024950054741 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000) * (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Int) = (1153722549350704687036408135650583206778913569801253082882125624343164850913659300074907539881548000369407965227716450703685257664491842623351169704572755359 : Int) * 18432898104572349644786521263229929671231926026030758291054964080464293455097302852870988888047861180768288626275455466687607539082178068480000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogK : Rat) * L2.lo)) = N3.frac (1153722549350704687036408135650583206778913569801253082882125624343164850913659300074907539881548000369407965227716450703685257664491842623351169704572755359) (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3111318160995777572706371274516142268756934251503256423660837060147751063960019020493229820513802018470620388128030803961551176 : Int) * 13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 + (560512371221540657679896359368421677334395803210323492066371701162466300908264723180248072980906288212594995451737040191647473648079 : Int) * 29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125) * (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) = (-9625924453818673149044370407116693435920912549297567680539248372921311382062989215883536133970494060516981594986482517327402233122953192060119200599 : Int) * 29789663791610776558570941610733524550225437883298279625127983842201502796802116926531334012394451782360112904530752656298828125 * 13166355788980249746276086616592806908022804304307684493610688628903066753640930609193563491462757986263063304482468190491148242201555763200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) = N3.frac (-9625924453818673149044370407116693435920912549297567680539248372921311382062989215883536133970494060516981594986482517327402233122953192060119200599) (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (990468941704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9625924453818673149044370407116693435920912549297567680539248372921311382062989215883536133970494060516981594986482517327402233122953192060119200599 : Int) * 990468941704 + (1 : Int) * 92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000) * (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) = (-9625924453725621780503422302040165710310711785287363051349397045210047505396318758316759679001024886478809501126783903058437031024721486460119200599 : Int) * 92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 * 990468941704 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) / q11EdgeS002G028082P02LogDown)) = N3.frac (-9625924453725621780503422302040165710310711785287363051349397045210047505396318758316759679001024886478809501126783903058437031024721486460119200599) (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9625924453725621780503422302040165710310711785287363051349397045210047505396318758316759679001024886478809501126783903058437031024721486460119200599 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000) * (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Int) = (1153722549351613468441666672639757608542654752755803733345440229152739659397849108404005509659151191053391399948695085492812058569565562773072919201612030561 : Int) * 92164490522861748223932606316149648356159630130153791455274820402321467275486514264354944440239305903841443131377277333438037695410890342400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) / q11EdgeS002G028082P02LogDown)) + ((q11EdgeS002G028082P02LogK : Rat) * L2.hi)) = N3.frac (1153722549351613468441666672639757608542654752755803733345440229152739659397849108404005509659151191053391399948695085492812058569565562773072919201612030561) (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1409410612988 : Int) * 900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 ≤ (1153722549350704687036408135650583206778913569801253082882125624343164850913659300074907539881548000369407965227716450703685257664491842623351169704572755359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644673505310327261273130972693815016637166174311049947513437268532867240348012654669344689556384874296221779119515857158294708549138381948407275395517251584 rfl
  have hInt115 : (1153722549350704687036408135650583206778913569801253082882125624343164850913659300074907539881548000369407965227716450703685257664491842623351169704572755359 : Int) * 1099511627776 < ((1409410612988 : Int)+1) * 900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255370347451994498726210885862333893090955213678733172166980899458553338514160336193496564742827097420979813960340366801061128320108594051592724604482748415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogK : Rat) * L2.lo))) = N3.frac (1409410612988) 1099511627776 := root129_rdn_cert (1409410612988 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1409410612990 : Int)-1) * 900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 < (1153722549351613468441666672639757608542654752755803733345440229152739659397849108404005509659151191053391399948695085492812058569565562773072919201612030561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743845374736380232361241687739739552834855503879916534402775287436437977961791119755840332015118024461675298750691002004014970780342628908570045349768462335 rfl
  have hInt119 : (1153722549351613468441666672639757608542654752755803733345440229152739659397849108404005509659151191053391399948695085492812058569565562773072919201612030561 : Int) * 1099511627776 ≤ (1409410612990 : Int) * 900043852762321759999341858556148909728121387989783119680418167991420578862172990862841254299211971717201593079856223959355836869246976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 156198478025941527638100170816409356893265884109866585277642880554982600900381871107000922284093947255526294329165221955340866088904347091429954650231537664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) / q11EdgeS002G028082P02LogDown)) + ((q11EdgeS002G028082P02LogK : Rat) * L2.hi))) = N3.frac (1409410612990) 1099511627776 := root129_rup_cert (1409410612990 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082P02LogPositive.lo = N3.frac (352352653247) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G028082P02LogPositive.hi = N3.frac (704705306495) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1409410612988 : Int) * 274877906944 = (352352653247 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogK : Rat) * L2.lo))) = q11EdgeS002G028082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1409410612990 : Int) * 549755813888 = (704705306495 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082P02LogY * q11EdgeS002G028082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P02LogY) * q11EdgeS002G028082P02LogP6) / ((1 : Rat) - (q11EdgeS002G028082P02LogY ^ 2))))) + ((q11EdgeS002G028082P02LogUp - q11EdgeS002G028082P02LogDown) / q11EdgeS002G028082P02LogDown)) + ((q11EdgeS002G028082P02LogK : Rat) * L2.hi))) = q11EdgeS002G028082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082P02LogValue : QI := ⟨((352352653247 : Rat) / 274877906944), ((704705306495 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P02LogValue_exact : logI q11EdgeS002G028082P02LogArgument = q11EdgeS002G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P02LogArgument q11EdgeS002G028082P02LogK q11EdgeS002G028082P02LogPositive q11EdgeS002G028082P02LogValue q11EdgeS002G028082P02LogK_exact q11EdgeS002G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02LogArgument = N3.frac (22299919351284673911622938594476282674361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (22299919351284673911622938594476282674361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22299919351284673911622938594476282674360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P02LogPositive.lo = N3.frac (352352653247) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G028082P02LogPositive.hi = N3.frac (704705306495) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082P02LogValue.lo = N3.frac (352352653247) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G028082P02LogValue.hi = N3.frac (704705306495) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (352352653247 : Int) * 274877906944 = (352352653247 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G028082P02LogPositive.lo = q11EdgeS002G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (704705306495 : Int) * 549755813888 = (704705306495 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082P02LogPositive.hi = q11EdgeS002G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P02AtanMagnitude : Rat := ((148584085266364376981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082P02AtanReduced : Rat := ((14922766393750000000 : Rat) / 148584085266364376981)
def q11EdgeS002G028082P02AtanRatio : Rat := ((14922766393750000000 : Rat) / 148584085266364376981)
def q11EdgeS002G028082P02AtanDown : Rat := ((110427406401 : Rat) / 1099511627776)
def q11EdgeS002G028082P02AtanUp : Rat := ((55213703201 : Rat) / 549755813888)
def q11EdgeS002G028082P02AtanIndex : Nat := 0
theorem q11EdgeS002G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P02AtanArgument = q11EdgeS002G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P02AtanArgument = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (148584085266364376981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148584085266364376981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P02AtanMagnitude = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148584085266364376981 : Int) * 14922766393750000000 = (148584085266364376981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082P02AtanArgument = q11EdgeS002G028082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P02AtanMagnitude = q11EdgeS002G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P02AtanMagnitude = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (148584085266364376981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133661318872614376980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (148584085266364376981 : Int) = (14922766393750000000 : Int) * 1 * (148584085266364376981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P02AtanMagnitude) = N3.frac (14922766393750000000) (148584085266364376981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P02AtanReduced = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hInt14 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 148584085266364376981 = (14922766393750000000 : Int) * 148584085266364376981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P02AtanMagnitude) = q11EdgeS002G028082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P02AtanIndex_exact : atIdx q11EdgeS002G028082P02AtanReduced = q11EdgeS002G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P02AtanReduced = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148584085266364376981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148584085266364376980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 148584085266364376981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29201954116364376980 rfl
  have hBridge13 : q11EdgeS002G028082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082P02AtanIndex]
theorem q11EdgeS002G028082P02AtanRatio_exact : (q11EdgeS002G028082P02AtanReduced - (q11EdgeS002G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P02AtanReduced * ((q11EdgeS002G028082P02AtanIndex : Rat) / 4)) = q11EdgeS002G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P02AtanReduced = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 148584085266364376981) * (148584085266364376981 : Int) = (14922766393750000000 : Int) * 148584085266364376981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082P02AtanReduced - ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (148584085266364376981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148584085266364376981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082P02AtanReduced * ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P02AtanReduced * ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (148584085266364376981 : Int) = (14922766393750000000 : Int) * 148584085266364376981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P02AtanReduced - ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P02AtanReduced * ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (148584085266364376981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P02AtanRatio = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hInt35 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148584085266364376981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 148584085266364376981 = (14922766393750000000 : Int) * 148584085266364376981 := rfl
  have hBridge38 : ((q11EdgeS002G028082P02AtanReduced - ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P02AtanReduced * ((q11EdgeS002G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P02AtanDown_exact : rdn q11EdgeS002G028082P02AtanRatio = q11EdgeS002G028082P02AtanDown := by
  have hBridge1 : q11EdgeS002G028082P02AtanRatio = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hInt2 : 0 < (148584085266364376981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (110427406401 : Int) * 148584085266364376981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83396460169943544619 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((110427406401 : Int)+1) * 148584085266364376981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65187625096420832361 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P02AtanRatio) = N3.frac (110427406401) 1099511627776 := root129_rdn_cert (110427406401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110427406401 : Int) * 1099511627776 = (110427406401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P02AtanRatio) = q11EdgeS002G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P02AtanUp_exact : rup q11EdgeS002G028082P02AtanRatio = q11EdgeS002G028082P02AtanUp := by
  have hBridge1 : q11EdgeS002G028082P02AtanRatio = N3.frac (14922766393750000000) (148584085266364376981) := rfl
  have hInt2 : 0 < (148584085266364376981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((110427406402 : Int)-1) * 148584085266364376981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83396460169943544618 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (110427406402 : Int) * 148584085266364376981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65187625096420832362 rfl
  have hBridge5 : (rup q11EdgeS002G028082P02AtanRatio) = N3.frac (110427406402) 1099511627776 := root129_rup_cert (110427406402 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P02AtanUp = N3.frac (55213703201) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110427406402 : Int) * 549755813888 = (55213703201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P02AtanRatio) = q11EdgeS002G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P02AtanH0 : Rat := ((990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G028082P02AtanH1 : Rat := ((817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G028082P02AtanH2 : Rat := ((135074648155336432082736323553844684210296119485693013693068977373562403677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G028082P02AtanH3 : Rat := ((15951433776344703760306430429829655768753222231815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G028082P02AtanH4 : Rat := ((13188436107000856379812727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P02AtanP1 : Rat := ((12194212084451615772801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G028082P02AtanP2 : Rat := ((148698808360585820084233862260810644451385601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G028082P02AtanP3 : Rat := ((1813264805854210563842568226069192342825842834468441834870858838401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G028082P02AtanP4 : Rat := ((22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G028082P02AtanP5 : Rat := ((269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G028082P02AtanP6 : Rat := ((3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G028082P02AtanH6_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 6 0 = q11EdgeS002G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P02AtanH5_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 5 1 = q11EdgeS002G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12194212084451615772801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH6)) = q11EdgeS002G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 5 0 q11EdgeS002G028082P02AtanH6 q11EdgeS002G028082P02AtanH5 q11EdgeS002G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_189997bbdc36d8d4 : q11EdgeS002G028082P02AtanH4 = N3.frac (13188436107000856379812727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanH4_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 4 2 = q11EdgeS002G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH4 = N3.frac (13188436107000856379812727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_189997bbdc36d8d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12194212084451615772801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12194212084451615772801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH5) = N3.frac (-12194212084451615772801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12194212084451615772801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13188436107000856379812727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH5)) = N3.frac (13188436107000856379812727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13188436107000856379812727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13188436107000856379812727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH5)) = q11EdgeS002G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 4 1 q11EdgeS002G028082P02AtanH5 q11EdgeS002G028082P02AtanH4 q11EdgeS002G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5b0f1c7b4cb34c9a : q11EdgeS002G028082P02AtanH3 = N3.frac (15951433776344703760306430429829655768753222231815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanH3_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 3 3 = q11EdgeS002G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH3 = N3.frac (15951433776344703760306430429829655768753222231815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b0f1c7b4cb34c9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH4 = N3.frac (13188436107000856379812727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_189997bbdc36d8d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12194212084451615772801 : Int) * (13188436107000856379812727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-17869176327889762847728961435636778208862248703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH4) = N3.frac (-17869176327889762847728961435636778208862248703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-17869176327889762847728961435636778208862248703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15951433776344703760306430429829655768753222231815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH4)) = N3.frac (15951433776344703760306430429829655768753222231815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15951433776344703760306430429829655768753222231815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15951433776344703760306430429829655768753222231815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH4)) = q11EdgeS002G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 3 2 q11EdgeS002G028082P02AtanH4 q11EdgeS002G028082P02AtanH3 q11EdgeS002G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2246547baddf5bda : q11EdgeS002G028082P02AtanH2 = N3.frac (135074648155336432082736323553844684210296119485693013693068977373562403677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanH2_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 2 4 = q11EdgeS002G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH2 = N3.frac (135074648155336432082736323553844684210296119485693013693068977373562403677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2246547baddf5bda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH3 = N3.frac (15951433776344703760306430429829655768753222231815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b0f1c7b4cb34c9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12194212084451615772801 : Int) * (15951433776344703760306430429829655768753222231815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-194515166519832259035516800672008301684028114745929216458940025193863815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH3) = N3.frac (-194515166519832259035516800672008301684028114745929216458940025193863815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-194515166519832259035516800672008301684028114745929216458940025193863815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135074648155336432082736323553844684210296119485693013693068977373562403677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH3)) = N3.frac (135074648155336432082736323553844684210296119485693013693068977373562403677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135074648155336432082736323553844684210296119485693013693068977373562403677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135074648155336432082736323553844684210296119485693013693068977373562403677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH3)) = q11EdgeS002G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 2 3 q11EdgeS002G028082P02AtanH3 q11EdgeS002G028082P02AtanH2 q11EdgeS002G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ece98ab3bdf4a6d : q11EdgeS002G028082P02AtanH1 = N3.frac (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanH1_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 1 5 = q11EdgeS002G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH1 = N3.frac (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ece98ab3bdf4a6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH2 = N3.frac (135074648155336432082736323553844684210296119485693013693068977373562403677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2246547baddf5bda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12194212084451615772801 : Int) * (135074648155336432082736323553844684210296119485693013693068977373562403677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1647128906838853670801243996333221687588840083245104297092981875976259266280119601070987478989277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH2) = N3.frac (-1647128906838853670801243996333221687588840083245104297092981875976259266280119601070987478989277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1647128906838853670801243996333221687588840083245104297092981875976259266280119601070987478989277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH2)) = N3.frac (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH2)) = q11EdgeS002G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 1 4 q11EdgeS002G028082P02AtanH2 q11EdgeS002G028082P02AtanH1 q11EdgeS002G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_115b065c33efbaf3 : q11EdgeS002G028082P02AtanH0 = N3.frac (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanH0_exact : hsum (-q11EdgeS002G028082P02AtanDown ^ 2) 0 6 = q11EdgeS002G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge8 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (-12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P02AtanH0 = N3.frac (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_115b065c33efbaf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P02AtanH1 = N3.frac (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ece98ab3bdf4a6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12194212084451615772801 : Int) * (817413622109033820709679624886277899059274720857576003538332073383625816626706252955627441033613929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3322571689572448888903166875326694908181626739493760389754071155584313883530486774341719172205955700115585216254404315043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH1) = N3.frac (-3322571689572448888903166875326694908181626739493760389754071155584313883530486774341719172205955700115585216254404315043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3322571689572448888903166875326694908181626739493760389754071155584313883530486774341719172205955700115585216254404315043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH1)) = N3.frac (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P02AtanDown ^ 2)) * q11EdgeS002G028082P02AtanH1)) = q11EdgeS002G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P02AtanDown ^ 2) 0 5 q11EdgeS002G028082P02AtanH1 q11EdgeS002G028082P02AtanH0 q11EdgeS002G028082P02AtanH1_exact hBridge33
theorem q11EdgeS002G028082P02AtanP0_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b575239b1722bf0 : q11EdgeS002G028082P02AtanP1 = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP1_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP1 = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b575239b1722bf0
  have hBridge2 : q11EdgeS002G028082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP0 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12194212084451615772801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12194212084451615772801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP0 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 0 q11EdgeS002G028082P02AtanP0 q11EdgeS002G028082P02AtanP1 q11EdgeS002G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c5907a1b3e22356 : q11EdgeS002G028082P02AtanP2 = N3.frac (148698808360585820084233862260810644451385601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP2_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP2 = N3.frac (148698808360585820084233862260810644451385601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c5907a1b3e22356
  have hBridge2 : q11EdgeS002G028082P02AtanP1 = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b575239b1722bf0
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12194212084451615772801 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (148698808360585820084233862260810644451385601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP1 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (148698808360585820084233862260810644451385601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148698808360585820084233862260810644451385601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (148698808360585820084233862260810644451385601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP1 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 1 q11EdgeS002G028082P02AtanP1 q11EdgeS002G028082P02AtanP2 q11EdgeS002G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5a4b0892d8fa549 : q11EdgeS002G028082P02AtanP3 = N3.frac (1813264805854210563842568226069192342825842834468441834870858838401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP3_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP3 = N3.frac (1813264805854210563842568226069192342825842834468441834870858838401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5a4b0892d8fa549
  have hBridge2 : q11EdgeS002G028082P02AtanP2 = N3.frac (148698808360585820084233862260810644451385601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1c5907a1b3e22356
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148698808360585820084233862260810644451385601 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1813264805854210563842568226069192342825842834468441834870858838401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP2 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (1813264805854210563842568226069192342825842834468441834870858838401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1813264805854210563842568226069192342825842834468441834870858838401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1813264805854210563842568226069192342825842834468441834870858838401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP2 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 2 q11EdgeS002G028082P02AtanP2 q11EdgeS002G028082P02AtanP3 q11EdgeS002G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ad83ab8f4ca8c371 : q11EdgeS002G028082P02AtanP4 = N3.frac (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP4_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP4 = N3.frac (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad83ab8f4ca8c371
  have hBridge2 : q11EdgeS002G028082P02AtanP3 = N3.frac (1813264805854210563842568226069192342825842834468441834870858838401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c5a4b0892d8fa549
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1813264805854210563842568226069192342825842834468441834870858838401 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP3 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP3 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 3 q11EdgeS002G028082P02AtanP3 q11EdgeS002G028082P02AtanP4 q11EdgeS002G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea262cc7a8abc863 : q11EdgeS002G028082P02AtanP5 = N3.frac (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP5_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP5 = N3.frac (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea262cc7a8abc863
  have hBridge2 : q11EdgeS002G028082P02AtanP4 = N3.frac (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad83ab8f4ca8c371
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22111335607858227386478203468656928484523969373963089879275993105989198782023048790131201 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP4 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP4 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 4 q11EdgeS002G028082P02AtanP4 q11EdgeS002G028082P02AtanP5 q11EdgeS002G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dcab045ef8029962 : q11EdgeS002G028082P02AtanP6 = N3.frac (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanP6_exact : (q11EdgeS002G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P02AtanP6 = N3.frac (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dcab045ef8029962
  have hBridge2 : q11EdgeS002G028082P02AtanP5 = N3.frac (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea262cc7a8abc863
  have hBridge3 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (110427406401 : Int) * (110427406401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12194212084451615772801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P02AtanDown ^ 2) = (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanDown) := pow_two q11EdgeS002G028082P02AtanDown
  have hBridge10 : (q11EdgeS002G028082P02AtanDown ^ 2) = N3.frac (12194212084451615772801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (269630315872710109673217409389697368933545611866707907773275813308033229982151603832641618305182114401797264001 : Int) * (12194212084451615772801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P02AtanP5 * (q11EdgeS002G028082P02AtanDown ^ 2)) = N3.frac (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P02AtanP5 * (q11EdgeS002G028082P02AtanDown ^ 2)) = q11EdgeS002G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P02AtanDown ^ 2) 5 q11EdgeS002G028082P02AtanP5 q11EdgeS002G028082P02AtanP6 q11EdgeS002G028082P02AtanP5_exact hBridge19
def q11EdgeS002G028082P02AtanSeries : QI := ⟨((132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Rat) / (385 * 2 ^ 520)), ((132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G028082P02AtanShifted : QI := ⟨((132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Rat) / (385 * 2 ^ 520)), ((132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS002G028082P02AtanPositive : QI := ⟨((37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Rat) / (7343292236328125 * 2 ^ 520)), ((37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS002G028082P02AtanValue : QI := ⟨((404262618937 : Rat) / 274877906944), ((808525237875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5dfe45d62c5d92e3 : q11EdgeS002G028082P02AtanSeries.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0fa4a9c5acd4d6c : q11EdgeS002G028082P02AtanSeries.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanSeries_exact : atser q11EdgeS002G028082P02AtanRatio = q11EdgeS002G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P02AtanRatio q11EdgeS002G028082P02AtanDown q11EdgeS002G028082P02AtanUp q11EdgeS002G028082P02AtanH0 q11EdgeS002G028082P02AtanP6 q11EdgeS002G028082P02AtanSeries
    q11EdgeS002G028082P02AtanDown_exact q11EdgeS002G028082P02AtanUp_exact q11EdgeS002G028082P02AtanH0_exact q11EdgeS002G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02AtanDown = N3.frac (110427406401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P02AtanUp = N3.frac (55213703201) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082P02AtanH0 = N3.frac (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_115b065c33efbaf3
  have hBridge7 : q11EdgeS002G028082P02AtanP6 = N3.frac (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dcab045ef8029962
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (110427406401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110427406401 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (110427406401 : Int) * (990843631373887358128625714345832876708755103499757292050049781112565020592953373158071741840647109402707135993253380634717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (109416292361566893275265982589686222937144627128950515894074093611198311456554996134570193049751094130838649275909765857517037488623517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) = N3.frac (109416292361566893275265982589686222937144627128950515894074093611198311456554996134570193049751094130838649275909765857517037488623517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (110427406401 : Int) * (3287929256149507928679544737665338267266063464228622976983403142878512618844333419195756695579987377179236716457743251289139032236801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (363077500186559340456467810041831240770526745359832075455952727890666181931530017437475719197528106502221645907260019153420823070205064095163201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) = N3.frac (363077500186559340456467810041831240770526745359832075455952727890666181931530017437475719197528106502221645907260019153420823070205064095163201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (363077500186559340456467810041831240770526745359832075455952727890666181931530017437475719197528106502221645907260019153420823070205064095163201 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (27929038475889180035112908464756249290040518873833236573534825222358937071656155187498132245963700500170895839020001473340063313092697238089477 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat)) = N3.frac (27929038475889180035112908464756249290040518873833236573534825222358937071656155187498132245963700500170895839020001473340063313092697238089477) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((109416292361566893275265982589686222937144627128950515894074093611198311456554996134570193049751094130838649275909765857517037488623517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (27929038475889180035112908464756249290040518873833236573534825222358937071656155187498132245963700500170895839020001473340063313092697238089477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) - ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat))) = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((109416292361566893275265982589686222937144627128950515894074093611198311456554996134570193049751094130838649275909765857517037488623517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (27929038475889180035112908464756249290040518873833236573534825222358937071656155187498132245963700500170895839020001473340063313092697238089477 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (132276180922411898729499266413634424422014539673584100897148357939943788319806602262018405416313887548700199795760172034962276031559077653018621804687823189637 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) + ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat))) = N3.frac (132276180922411898729499266413634424422014539673584100897148357939943788319806602262018405416313887548700199795760172034962276031559077653018621804687823189637) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55213703201 : Int) * 1099511627776 - (110427406401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G028082P02AtanUp - q11EdgeS002G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((132276180922411898729499266413634424422014539673584100897148357939943788319806602262018405416313887548700199795760172034962276031559077653018621804687823189637 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) + ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P02AtanUp - q11EdgeS002G028082P02AtanDown)) = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082P02AtanSeries.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dfe45d62c5d92e3
  have hBridge52 : q11EdgeS002G028082P02AtanSeries.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0fa4a9c5acd4d6c
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) - ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat))) = q11EdgeS002G028082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanH0) + ((q11EdgeS002G028082P02AtanDown * q11EdgeS002G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P02AtanUp - q11EdgeS002G028082P02AtanDown)) = q11EdgeS002G028082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4c05502b636f60af : q11EdgeS002G028082P02AtanShifted.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54156c47d180d08d : q11EdgeS002G028082P02AtanShifted.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanShifted_exact : atanS q11EdgeS002G028082P02AtanReduced = q11EdgeS002G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P02AtanReduced q11EdgeS002G028082P02AtanRatio q11EdgeS002G028082P02AtanIndex q11EdgeS002G028082P02AtanSeries q11EdgeS002G028082P02AtanShifted
    q11EdgeS002G028082P02AtanIndex_exact q11EdgeS002G028082P02AtanRatio_exact q11EdgeS002G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02AtanSeries.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dfe45d62c5d92e3
  have hBridge5 : q11EdgeS002G028082P02AtanSeries.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0fa4a9c5acd4d6c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082P02AtanSeries.lo) = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082P02AtanSeries.hi) = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082P02AtanShifted.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c05502b636f60af
  have hBridge17 : q11EdgeS002G028082P02AtanShifted.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54156c47d180d08d
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082P02AtanSeries.lo) = q11EdgeS002G028082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082P02AtanSeries.hi) = q11EdgeS002G028082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ffd5d958e5f290ed : q11EdgeS002G028082P02AtanPositive.lo = N3.frac (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c26f898f0b7958e5 : q11EdgeS002G028082P02AtanPositive.hi = N3.frac (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P02AtanPositive_exact : atanP q11EdgeS002G028082P02AtanMagnitude = q11EdgeS002G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P02AtanMagnitude q11EdgeS002G028082P02AtanReduced q11EdgeS002G028082P02AtanShifted q11EdgeS002G028082P02AtanPositive
    q11EdgeS002G028082P02AtanReduced_exact q11EdgeS002G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02AtanMagnitude = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (148584085266364376981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133661318872614376980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P02AtanShifted.lo = N3.frac (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c05502b636f60af
  have hBridge24 : q11EdgeS002G028082P02AtanShifted.hi = N3.frac (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54156c47d180d08d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (132276180923613771921370923422716339355484908701297311182074371833024563749262370381464015180060205398379644204656705403444017581373825123655147794530744907397 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P02AtanShifted.hi) = N3.frac (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (132276180922390393369872831745007387482496677361630769697615506347782166504385385880473230176819513986870807746375040445166230630424605804267540427814494292347 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P02AtanShifted.lo) = N3.frac (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P02AtanPositive.lo = N3.frac (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffd5d958e5f290ed
  have hBridge46 : q11EdgeS002G028082P02AtanPositive.hi = N3.frac (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c26f898f0b7958e5
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P02AtanShifted.hi) = q11EdgeS002G028082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P02AtanShifted.lo) = q11EdgeS002G028082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P02AtanValue_exact : atanI q11EdgeS002G028082P02AtanArgument = q11EdgeS002G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P02AtanArgument q11EdgeS002G028082P02AtanMagnitude q11EdgeS002G028082P02AtanPositive q11EdgeS002G028082P02AtanValue
    q11EdgeS002G028082P02AtanMagnitude_exact q11EdgeS002G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02AtanArgument = N3.frac (148584085266364376981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (148584085266364376981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148584085266364376981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P02AtanPositive.lo = N3.frac (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffd5d958e5f290ed
  have hBridge10 : q11EdgeS002G028082P02AtanPositive.hi = N3.frac (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c26f898f0b7958e5
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1617050475748 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16847006664911674096865467781130472570831318684114795966256601102881314331178692092818904235399590245938699599440491822593100196347573347107208149926122259146262809826820096 rfl
  have hInt13 : (37069122633087798709320485282778628882243594162274719762449132626731870617336710068503147700071176180572920256888628174062884573859565747459662699267784229920304034621173071 : Int) * 1099511627776 < ((1617050475748 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8358101015888618302236092884442040901236825070416802912764742431458915901137301979782275475509871764123127868341720724177872679055744179403421512512072940853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P02AtanPositive.lo) = N3.frac (1617050475748) 1099511627776 := root129_rdn_cert (1617050475748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1617050475750 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17298006882991186150601194089532698439935084254928655032004928536926933737525563016061775680602375329459812837697617920905142831662666058342987016442765326716909856564969471 rfl
  have hInt17 : (37069122633111132803522631039034439881611466607548736761809802658501247919533578117751974114508678762392012055907837367625266979153288274872999210501418756835274480296645297 : Int) * 1099511627776 ≤ (1617050475750 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7907100797809106248500366576039815032133059499602943847016414997413296494790431056539404030307086680602014630084594625865830043740651468167642645995429873283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS002G028082P02AtanPositive.hi) = N3.frac (1617050475750) 1099511627776 := root129_rup_cert (1617050475750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P02AtanValue.lo = N3.frac (404262618937) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G028082P02AtanValue.hi = N3.frac (808525237875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617050475748 : Int) * 274877906944 = (404262618937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P02AtanPositive.lo) = q11EdgeS002G028082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617050475750 : Int) * 549755813888 = (808525237875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P02AtanPositive.hi) = q11EdgeS002G028082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P02 : EV := ⟨⟨((-54867972343 : Rat) / 137438953472), ((-438943778741 : Rat) / 1099511627776)⟩, ⟨((352352653247 : Rat) / 549755813888), ((704705306495 : Rat) / 1099511627776)⟩, ⟨((404262618937 : Rat) / 274877906944), ((808525237875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G028082P02AtU_exact : edge q11EdgeS002G028082P02U q11EdgeS002G028082Y = q11EdgeS002G028082P02 := by
  refine q11Edge082_exact q11EdgeS002G028082P02U q11EdgeS002G028082Y q11EdgeS002G028082P02LogArgument q11EdgeS002G028082P02AtanArgument q11EdgeS002G028082P02LogValue q11EdgeS002G028082P02AtanValue q11EdgeS002G028082P02
    q11EdgeS002G028082P02LogArgument_exact q11EdgeS002G028082P02AtanArgument_exact q11EdgeS002G028082P02LogValue_exact q11EdgeS002G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P02U = N3.frac (148584085266364376981) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (148584085266364376981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148584085266364376981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P02LogValue.lo = N3.frac (352352653247) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G028082P02LogValue.hi = N3.frac (704705306495) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (352352653247 : Int) * (549755813888 : Int) = (352352653247 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) = N3.frac (352352653247) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (704705306495 : Int) * (1099511627776 : Int) = (704705306495 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) = N3.frac (704705306495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P02AtanValue.lo = N3.frac (404262618937) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G028082P02AtanValue.hi = N3.frac (808525237875) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((352352653247 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-197403160641 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-197403160641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148584085266364376981 : Int) * (-197403160641 : Int) * (43248491484346143743525519360000 : Int) = (-29330968052532168383220225604821 : Int) * 78668547729368845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (-29330968052532168383220225604821) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (404262618937 : Int) * (270303071777163398397034496 : Int) = (75408957801530324355546875 : Int) * 15733709545873769 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.lo) = N3.frac (75408957801530324355546875) (270303071777163398397034496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (270303071777163398397034496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-29330968052532168383220225604821 : Int) * 270303071777163398397034496 + (75408957801530324355546875 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (-17265534804287316486332725604821 : Int) * 43248491484346143743525519360000 * 270303071777163398397034496 := rfl
  have hBridge57 : ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.lo)) = N3.frac (-17265534804287316486332725604821) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((704705306495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-394806321281 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-394806321281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148584085266364376981 : Int) * (-394806321281 : Int) * (86496982968692287487051038720000 : Int) = (-58661936104915752681174086832661 : Int) * 78668547729368845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (-58661936104915752681174086832661) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (808525237875 : Int) * (540606143554326796794068992 : Int) = (150817915603247183291015625 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.hi) = N3.frac (150817915603247183291015625) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-58661936104915752681174086832661 : Int) * 540606143554326796794068992 + (150817915603247183291015625 : Int) * 86496982968692287487051038720000) * (86496982968692287487051038720000 : Int) = (-34531069608396203354611586832661 : Int) * 86496982968692287487051038720000 * 540606143554326796794068992 := rfl
  have hBridge77 : ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.hi)) = N3.frac (-34531069608396203354611586832661) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-438943778744 : Int) * 43248491484346143743525519360000 ≤ (-17265534804287316486332725604821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31472925389109465978036660731904 rfl
  have hInt80 : (-17265534804287316486332725604821 : Int) * 1099511627776 < ((-438943778744 : Int)+1) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11775566095236677765488858628095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.lo))) = N3.frac (-438943778744) 1099511627776 := root129_rdn_cert (-438943778744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86496982968692287487051038720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-438943778741 : Int)-1) * 86496982968692287487051038720000 < (-34531069608396203354611586832661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86137324630688735363490658648063 rfl
  have hInt84 : (-34531069608396203354611586832661 : Int) * 1099511627776 ≤ (-438943778741 : Int) * 86496982968692287487051038720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359658338003552123560380071936 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.hi))) = N3.frac (-438943778741) 1099511627776 := root129_rup_cert (-438943778741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P02.g.lo = N3.frac (-54867972343) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-438943778744 : Int) * 137438953472 = (-54867972343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.lo))) = q11EdgeS002G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P02.g.hi = N3.frac (-438943778741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-438943778741 : Int) * 1099511627776 = (-438943778741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P02AtanValue.hi))) = q11EdgeS002G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P02.l.lo = N3.frac (352352653247) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (352352653247 : Int) * 549755813888 = (352352653247 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.lo) = q11EdgeS002G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P02.l.hi = N3.frac (704705306495) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (704705306495 : Int) * 1099511627776 = (704705306495 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P02LogValue.hi) = q11EdgeS002G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P02.a.lo = N3.frac (404262618937) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404262618937 : Int) * 274877906944 = (404262618937 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G028082P02AtanValue.lo = q11EdgeS002G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P02.a.hi = N3.frac (808525237875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808525237875 : Int) * 549755813888 = (808525237875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G028082P02AtanValue.hi = q11EdgeS002G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P02_exact : edge (q11EdgeS002G028082X - pinnedEdge 2) q11EdgeS002G028082Y = q11EdgeS002G028082P02 := by
  rw [q11EdgeS002G028082P02U_exact]
  exact q11EdgeS002G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
