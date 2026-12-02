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
def q11EdgeS002G028082P00U : Rat := ((168251222198706588231 : Rat) / 78668547729368845000)
def q11EdgeS002G028082P00LogArgument : Rat := ((28531162728200970998156507270404187709361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082P00AtanArgument : Rat := ((168251222198706588231 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082P00U_exact : q11EdgeS002G028082X - pinnedEdge 0 = q11EdgeS002G028082P00U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (8 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (168251222198706588231 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 0) = N3.frac (168251222198706588231) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P00U = N3.frac (168251222198706588231) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168251222198706588231 : Int) * 78668547729368845000 = (168251222198706588231 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 0) = q11EdgeS002G028082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P00LogArgument_exact : q11EdgeS002G028082P00U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P00LogArgument := by
  have hBridge1 : q11EdgeS002G028082P00U = N3.frac (168251222198706588231) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168251222198706588231 : Int) * (168251222198706588231 : Int) * (6188740401847984058415342056634025000000 : Int) = (28308473771358536618117444770404187709361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082P00U * q11EdgeS002G028082P00U) = N3.frac (28308473771358536618117444770404187709361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00U ^ 2) = (q11EdgeS002G028082P00U * q11EdgeS002G028082P00U) := pow_two q11EdgeS002G028082P00U
  have hBridge8 : (q11EdgeS002G028082P00U ^ 2) = N3.frac (28308473771358536618117444770404187709361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28308473771358536618117444770404187709361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P00U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P00LogArgument = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 = (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P00U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P00AtanArgument_exact : q11EdgeS002G028082P00U / q11EdgeS002G028082Y = q11EdgeS002G028082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P00U = N3.frac (168251222198706588231) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168251222198706588231 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (168251222198706588231 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P00U / q11EdgeS002G028082Y) = N3.frac (168251222198706588231) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P00AtanArgument = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168251222198706588231 : Int) * 14922766393750000000 = (168251222198706588231 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P00U / q11EdgeS002G028082Y) = q11EdgeS002G028082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P00LogK : Int := 2
def q11EdgeS002G028082P00LogDown : Rat := ((633617326319 : Rat) / 549755813888)
def q11EdgeS002G028082P00LogUp : Rat := ((1267234652639 : Rat) / 1099511627776)
def q11EdgeS002G028082P00LogY : Rat := ((83861512431 : Rat) / 1183373140207)
theorem q11EdgeS002G028082P00LogK_exact : logRed q11EdgeS002G028082P00LogArgument = q11EdgeS002G028082P00LogK := by
  have hBridge1 : q11EdgeS002G028082P00LogArgument = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2323394191872890682411975769762128604241 : Int) * 28531162728200970998156507270404187709361 + (-10711248730078937727392042580626542267276 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P00LogArgument.num = (28531162728200970998156507270404187709361 : Int) ∧ q11EdgeS002G028082P00LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (2323394191872890682411975769762128604241) (-10711248730078937727392042580626542267276) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28531162728200970998156507270404187709361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28531162728200970998156507270404187709361 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28531162728200970998156507270404187709361 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (28531162728200970998156507270404187709361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P00LogArgument / pow2z (2 : Int)) = N3.frac (28531162728200970998156507270404187709361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (28531162728200970998156507270404187709361 : Int) * 3 ≤ (4 : Int) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13426358244964831940175951094931836871917 rfl
  have hBridge42 : (q11EdgeS002G028082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24754961607391936233661368226536100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24754961607391936233661368226536099999999 rfl
  have hInt45 : (2 : Int) * 24754961607391936233661368226536100000000 ≤ (28531162728200970998156507270404187709361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36083564969819040527146785358140363128083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28531162728200970998156507270404187709361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G028082P00LogDown_exact : rdn (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK) = q11EdgeS002G028082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogArgument = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28531162728200970998156507270404187709361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK) = N3.frac (28531162728200970998156507270404187709361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267234652638 : Int) * 24754961607391936233661368226536100000000 ≤ (28531162728200970998156507270404187709361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15844236060718836614602240299334102811136 rfl
  have hInt18 : (28531162728200970998156507270404187709361 : Int) * 1099511627776 < ((1267234652638 : Int)+1) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8910725546673099619059127927201997188863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK)) = N3.frac (1267234652638) 1099511627776 := root129_rdn_cert (1267234652638 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P00LogDown = N3.frac (633617326319) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267234652638 : Int) * 549755813888 = (633617326319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK)) = q11EdgeS002G028082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P00LogUp_exact : rup (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK) = q11EdgeS002G028082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G028082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogArgument = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24754961607391936233661368226536100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28531162728200970998156507270404187709361 : Int) * 1 * (24754961607391936233661368226536100000000 : Int) = (28531162728200970998156507270404187709361 : Int) * 6188740401847984058415342056634025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK) = N3.frac (28531162728200970998156507270404187709361) (24754961607391936233661368226536100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24754961607391936233661368226536100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267234652639 : Int)-1) * 24754961607391936233661368226536100000000 < (28531162728200970998156507270404187709361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15844236060718836614602240299334102811135 rfl
  have hInt18 : (28531162728200970998156507270404187709361 : Int) * 1099511627776 ≤ (1267234652639 : Int) * 24754961607391936233661368226536100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8910725546673099619059127927201997188864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK)) = N3.frac (1267234652639) 1099511627776 := root129_rup_cert (1267234652639 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P00LogUp = N3.frac (1267234652639) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267234652639 : Int) * 1099511627776 = (1267234652639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P00LogArgument / pow2z q11EdgeS002G028082P00LogK)) = q11EdgeS002G028082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P00LogY_exact : logCoordinate q11EdgeS002G028082P00LogDown = q11EdgeS002G028082P00LogY := by
  have hBridge1 : q11EdgeS002G028082P00LogDown = N3.frac (633617326319) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((633617326319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (83861512431 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P00LogDown - (1 : Rat)) = N3.frac (83861512431) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((633617326319 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1183373140207 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P00LogDown + (1 : Rat)) = N3.frac (1183373140207) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83861512431 : Int) * 549755813888 * (1183373140207 : Int) = (83861512431 : Int) * 549755813888 * (1183373140207 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P00LogDown - (1 : Rat)) / (q11EdgeS002G028082P00LogDown + (1 : Rat))) = N3.frac (83861512431) (1183373140207) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P00LogDown = ((q11EdgeS002G028082P00LogDown - (1 : Rat)) / (q11EdgeS002G028082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P00LogDown = N3.frac (83861512431) (1183373140207) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt23 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83861512431 : Int) * 1183373140207 = (83861512431 : Int) * 1183373140207 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P00LogDown = q11EdgeS002G028082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P00LogH0 : Rat := ((2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268 : Rat) / 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865)
def q11EdgeS002G028082P00LogH1 : Rat := ((1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769 : Rat) / 4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155)
def q11EdgeS002G028082P00LogH2 : Rat := ((212217975256844729927715078443804516029557357589742307031204126256476055648 : Rat) / 1057282332388758971048658122114392202091630612276648709932526604595434928865)
def q11EdgeS002G028082P00LogH3 : Rat := ((21656064137581257220795472096645664185880592777975 : Rat) / 151000211475439626116629649075414538201596304993677)
def q11EdgeS002G028082P00LogH4 : Rat := ((15467386658002069787799188 : Rat) / 138636826907374231920282051)
def q11EdgeS002G028082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P00LogP1 : Rat := ((7032753267214767529761 : Rat) / 1400371988963376080002849)
def q11EdgeS002G028082P00LogP2 : Rat := ((49459618517519987382190510050213642020717121 : Rat) / 1961041707473241897618566871109279716903848116801)
def q11EdgeS002G028082P00LogP3 : Rat := ((347837293724284708091828267762053269817747842362676871462929738081 : Rat) / 2746187876334438885840670447050369356082157434484801843980588583364766049)
def q11EdgeS002G028082P00LogP4 : Rat := ((2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641 : Rat) / 3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601)
def q11EdgeS002G028082P00LogP5 : Rat := ((17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801 : Rat) / 5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249)
def q11EdgeS002G028082P00LogP6 : Rat := ((120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561 : Rat) / 7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401)
theorem q11EdgeS002G028082P00LogH6_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 6 0 = q11EdgeS002G028082P00LogH6 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P00LogH5_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 5 1 = q11EdgeS002G028082P00LogH5 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1400371988963376080002849 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH6)) = q11EdgeS002G028082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 5 0 q11EdgeS002G028082P00LogH6 q11EdgeS002G028082P00LogH5 q11EdgeS002G028082P00LogH6_exact hBridge32
theorem q11EdgeS002G028082P00LogH4_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 4 2 = q11EdgeS002G028082P00LogH4 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH4 = N3.frac (15467386658002069787799188) (138636826907374231920282051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15404091878597136880031339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (1 : Int) * (15404091878597136880031339 : Int) = (7032753267214767529761 : Int) * 1400371988963376080002849 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH5) = N3.frac (7032753267214767529761) (15404091878597136880031339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15404091878597136880031339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138636826907374231920282051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15404091878597136880031339 + (7032753267214767529761 : Int) * 9) * (138636826907374231920282051 : Int) = (15467386658002069787799188 : Int) * 9 * 15404091878597136880031339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH5)) = N3.frac (15467386658002069787799188) (138636826907374231920282051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138636826907374231920282051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138636826907374231920282051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15467386658002069787799188 : Int) * 138636826907374231920282051 = (15467386658002069787799188 : Int) * 138636826907374231920282051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH5)) = q11EdgeS002G028082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 4 1 q11EdgeS002G028082P00LogH5 q11EdgeS002G028082P00LogH4 q11EdgeS002G028082P00LogH5_exact hBridge32
theorem q11EdgeS002G028082P00LogH3_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 3 3 = q11EdgeS002G028082P00LogH3 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH3 = N3.frac (21656064137581257220795472096645664185880592777975) (151000211475439626116629649075414538201596304993677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH4 = N3.frac (15467386658002069787799188) (138636826907374231920282051) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138636826907374231920282051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21571458782205660873804235582202076885942329284811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (15467386658002069787799188 : Int) * (21571458782205660873804235582202076885942329284811 : Int) = (12086479339370906713033787777655328562609070452 : Int) * 1400371988963376080002849 * 138636826907374231920282051 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH4) = N3.frac (12086479339370906713033787777655328562609070452) (21571458782205660873804235582202076885942329284811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21571458782205660873804235582202076885942329284811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151000211475439626116629649075414538201596304993677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21571458782205660873804235582202076885942329284811 + (12086479339370906713033787777655328562609070452 : Int) * 7) * (151000211475439626116629649075414538201596304993677 : Int) = (21656064137581257220795472096645664185880592777975 : Int) * 7 * 21571458782205660873804235582202076885942329284811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH4)) = N3.frac (21656064137581257220795472096645664185880592777975) (151000211475439626116629649075414538201596304993677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151000211475439626116629649075414538201596304993677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151000211475439626116629649075414538201596304993677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21656064137581257220795472096645664185880592777975 : Int) * 151000211475439626116629649075414538201596304993677 = (21656064137581257220795472096645664185880592777975 : Int) * 151000211475439626116629649075414538201596304993677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH4)) = q11EdgeS002G028082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 3 2 q11EdgeS002G028082P00LogH4 q11EdgeS002G028082P00LogH3 q11EdgeS002G028082P00LogH4_exact hBridge32
theorem q11EdgeS002G028082P00LogH2_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 2 4 = q11EdgeS002G028082P00LogH2 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH2 = N3.frac (212217975256844729927715078443804516029557357589742307031204126256476055648) (1057282332388758971048658122114392202091630612276648709932526604595434928865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH3 = N3.frac (21656064137581257220795472096645664185880592777975) (151000211475439626116629649075414538201596304993677) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151000211475439626116629649075414538201596304993677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211456466477751794209731624422878440418326122455329741986505320919086985773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (21656064137581257220795472096645664185880592777975 : Int) * (211456466477751794209731624422878440418326122455329741986505320919086985773 : Int) = (152301755818587143596690804185215122246247026882513008939761067477813975 : Int) * 1400371988963376080002849 * 151000211475439626116629649075414538201596304993677 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH3) = N3.frac (152301755818587143596690804185215122246247026882513008939761067477813975) (211456466477751794209731624422878440418326122455329741986505320919086985773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211456466477751794209731624422878440418326122455329741986505320919086985773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1057282332388758971048658122114392202091630612276648709932526604595434928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211456466477751794209731624422878440418326122455329741986505320919086985773 + (152301755818587143596690804185215122246247026882513008939761067477813975 : Int) * 5) * (1057282332388758971048658122114392202091630612276648709932526604595434928865 : Int) = (212217975256844729927715078443804516029557357589742307031204126256476055648 : Int) * 5 * 211456466477751794209731624422878440418326122455329741986505320919086985773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH3)) = N3.frac (212217975256844729927715078443804516029557357589742307031204126256476055648) (1057282332388758971048658122114392202091630612276648709932526604595434928865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1057282332388758971048658122114392202091630612276648709932526604595434928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1057282332388758971048658122114392202091630612276648709932526604595434928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212217975256844729927715078443804516029557357589742307031204126256476055648 : Int) * 1057282332388758971048658122114392202091630612276648709932526604595434928865 = (212217975256844729927715078443804516029557357589742307031204126256476055648 : Int) * 1057282332388758971048658122114392202091630612276648709932526604595434928865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH3)) = q11EdgeS002G028082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 2 3 q11EdgeS002G028082P00LogH3 q11EdgeS002G028082P00LogH2 q11EdgeS002G028082P00LogH3_exact hBridge32
theorem q11EdgeS002G028082P00LogH1_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 1 5 = q11EdgeS002G028082P00LogH1 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH1 = N3.frac (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769) (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH2 = N3.frac (212217975256844729927715078443804516029557357589742307031204126256476055648) (1057282332388758971048658122114392202091630612276648709932526604595434928865) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1057282332388758971048658122114392202091630612276648709932526604595434928865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (212217975256844729927715078443804516029557357589742307031204126256476055648 : Int) * (1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385 : Int) = (1492476658849277468827664453924534041504631611115591616813629390027757392007199524816365732140128 : Int) * 1400371988963376080002849 * 1057282332388758971048658122114392202091630612276648709932526604595434928865 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH2) = N3.frac (1492476658849277468827664453924534041504631611115591616813629390027757392007199524816365732140128) (1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385 + (1492476658849277468827664453924534041504631611115591616813629390027757392007199524816365732140128 : Int) * 3) * (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 : Int) = (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769 : Int) * 3 * 1480588562703083697973195670156343496705996616899014563352684392466429864064776489581534943312336385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH2)) = N3.frac (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769) (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769 : Int) * 4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 = (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769 : Int) * 4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH2)) = q11EdgeS002G028082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 1 4 q11EdgeS002G028082P00LogH2 q11EdgeS002G028082P00LogH1 q11EdgeS002G028082P00LogH2_exact hBridge32
theorem q11EdgeS002G028082P00LogH0_exact : hsum (q11EdgeS002G028082P00LogY ^ 2) 0 6 = q11EdgeS002G028082P00LogH0 := by
  have hBridge1 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt2 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge6 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge8 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P00LogH0 = N3.frac (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268) (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P00LogH1 = N3.frac (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769) (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155) := rfl
  have hInt19 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7032753267214767529761 : Int) * (1485065992679631530379678663518117098830510511732361338203125280636513136240798088155984040508756769 : Int) * (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) = (3481367570682406894804588881368854451161859533216456891831941493458691697786067555059071272516083904441106590655772567403 : Int) * 1400371988963376080002849 * 4441765688109251093919587010469030490117989850697043690058053177399289592194329468744604829937009155 := rfl
  have hBridge23 : ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH1) = N3.frac (3481367570682406894804588881368854451161859533216456891831941493458691697786067555059071272516083904441106590655772567403) (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 + (3481367570682406894804588881368854451161859533216456891831941493458691697786067555059071272516083904441106590655772567403 : Int) * 1) * (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) = (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268 : Int) * 1 * 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH1)) = N3.frac (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268) (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268 : Int) * 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 = (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268 : Int) * 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P00LogY ^ 2) * q11EdgeS002G028082P00LogH1)) = q11EdgeS002G028082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 0 5 q11EdgeS002G028082P00LogH1 q11EdgeS002G028082P00LogH0 q11EdgeS002G028082P00LogH1_exact hBridge32
theorem q11EdgeS002G028082P00LogP0_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P00LogP0 := by
  have hBridge1 : q11EdgeS002G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P00LogP1_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P00LogP1 := by
  have hBridge1 : q11EdgeS002G028082P00LogP1 = N3.frac (7032753267214767529761) (1400371988963376080002849) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7032753267214767529761 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP0 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7032753267214767529761 : Int) * 1400371988963376080002849 = (7032753267214767529761 : Int) * 1400371988963376080002849 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP0 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 0 q11EdgeS002G028082P00LogP0 q11EdgeS002G028082P00LogP1 q11EdgeS002G028082P00LogP0_exact hBridge19
theorem q11EdgeS002G028082P00LogP2_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P00LogP2 := by
  have hBridge1 : q11EdgeS002G028082P00LogP2 = N3.frac (49459618517519987382190510050213642020717121) (1961041707473241897618566871109279716903848116801) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP1 = N3.frac (7032753267214767529761) (1400371988963376080002849) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1961041707473241897618566871109279716903848116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7032753267214767529761 : Int) * (7032753267214767529761 : Int) * (1961041707473241897618566871109279716903848116801 : Int) = (49459618517519987382190510050213642020717121 : Int) * 1400371988963376080002849 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP1 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (49459618517519987382190510050213642020717121) (1961041707473241897618566871109279716903848116801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1961041707473241897618566871109279716903848116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1961041707473241897618566871109279716903848116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49459618517519987382190510050213642020717121 : Int) * 1961041707473241897618566871109279716903848116801 = (49459618517519987382190510050213642020717121 : Int) * 1961041707473241897618566871109279716903848116801 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP1 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 1 q11EdgeS002G028082P00LogP1 q11EdgeS002G028082P00LogP2 q11EdgeS002G028082P00LogP1_exact hBridge19
theorem q11EdgeS002G028082P00LogP3_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P00LogP3 := by
  have hBridge1 : q11EdgeS002G028082P00LogP3 = N3.frac (347837293724284708091828267762053269817747842362676871462929738081) (2746187876334438885840670447050369356082157434484801843980588583364766049) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP2 = N3.frac (49459618517519987382190510050213642020717121) (1961041707473241897618566871109279716903848116801) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (1961041707473241897618566871109279716903848116801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2746187876334438885840670447050369356082157434484801843980588583364766049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49459618517519987382190510050213642020717121 : Int) * (7032753267214767529761 : Int) * (2746187876334438885840670447050369356082157434484801843980588583364766049 : Int) = (347837293724284708091828267762053269817747842362676871462929738081 : Int) * 1961041707473241897618566871109279716903848116801 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP2 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (347837293724284708091828267762053269817747842362676871462929738081) (2746187876334438885840670447050369356082157434484801843980588583364766049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2746187876334438885840670447050369356082157434484801843980588583364766049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2746187876334438885840670447050369356082157434484801843980588583364766049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347837293724284708091828267762053269817747842362676871462929738081 : Int) * 2746187876334438885840670447050369356082157434484801843980588583364766049 = (347837293724284708091828267762053269817747842362676871462929738081 : Int) * 2746187876334438885840670447050369356082157434484801843980588583364766049 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP2 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 2 q11EdgeS002G028082P00LogP2 q11EdgeS002G028082P00LogP3 q11EdgeS002G028082P00LogP2_exact hBridge19
theorem q11EdgeS002G028082P00LogP4_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P00LogP4 := by
  have hBridge1 : q11EdgeS002G028082P00LogP4 = N3.frac (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641) (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP3 = N3.frac (347837293724284708091828267762053269817747842362676871462929738081) (2746187876334438885840670447050369356082157434484801843980588583364766049) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (2746187876334438885840670447050369356082157434484801843980588583364766049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347837293724284708091828267762053269817747842362676871462929738081 : Int) * (7032753267214767529761 : Int) * (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 : Int) = (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641 : Int) * 2746187876334438885840670447050369356082157434484801843980588583364766049 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP3 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641) (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641 : Int) * 3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 = (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641 : Int) * 3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP3 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 3 q11EdgeS002G028082P00LogP3 q11EdgeS002G028082P00LogP4 q11EdgeS002G028082P00LogP3_exact hBridge19
theorem q11EdgeS002G028082P00LogP5_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P00LogP5 := by
  have hBridge1 : q11EdgeS002G028082P00LogP5 = N3.frac (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801) (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP4 = N3.frac (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641) (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2446253863898606034402862600680079836956286485450367289426877926428148194758563102528641 : Int) * (7032753267214767529761 : Int) * (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 : Int) = (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801 : Int) * 3845684578449568046683625117289203887548043160776661203513465954458259387181237635276714138473601 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP4 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801) (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801 : Int) * 5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 = (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801 : Int) * 5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP4 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 4 q11EdgeS002G028082P00LogP4 q11EdgeS002G028082P00LogP5 q11EdgeS002G028082P00LogP4_exact hBridge19
theorem q11EdgeS002G028082P00LogP6_exact : (q11EdgeS002G028082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P00LogP6 := by
  have hBridge1 : q11EdgeS002G028082P00LogP6 = N3.frac (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561) (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401) := rfl
  have hBridge2 : q11EdgeS002G028082P00LogP5 = N3.frac (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801) (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249) := rfl
  have hBridge3 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hInt4 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge8 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge10 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge9.trans hBridge8
  have hInt11 : (5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17203899853769670844710451464064978878630304021962383806486814145018112763145908221379884079152063400322384801 : Int) * (7032753267214767529761 : Int) * (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 : Int) = (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561 : Int) * 5385388962049204097389778610416346203991596762032568247342078904108967927234917780162985651817413845914966273444591289249 * 1400371988963376080002849 := rfl
  have hBridge15 : (q11EdgeS002G028082P00LogP5 * (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561) (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561 : Int) * 7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 = (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561 : Int) * 7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 := rfl
  have hBridge19 : (q11EdgeS002G028082P00LogP5 * (q11EdgeS002G028082P00LogY ^ 2)) = q11EdgeS002G028082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00LogY ^ 2) 5 q11EdgeS002G028082P00LogP5 q11EdgeS002G028082P00LogP6 q11EdgeS002G028082P00LogP5_exact hBridge19
def q11EdgeS002G028082P00LogPositive : QI := ⟨((1680345514061 : Rat) / 1099511627776), ((1680345514063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P00LogPositive_exact : logPos q11EdgeS002G028082P00LogArgument q11EdgeS002G028082P00LogK = q11EdgeS002G028082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P00LogArgument q11EdgeS002G028082P00LogK q11EdgeS002G028082P00LogDown q11EdgeS002G028082P00LogUp q11EdgeS002G028082P00LogY q11EdgeS002G028082P00LogH0 q11EdgeS002G028082P00LogP6 q11EdgeS002G028082P00LogPositive
    q11EdgeS002G028082P00LogDown_exact q11EdgeS002G028082P00LogUp_exact q11EdgeS002G028082P00LogY_exact q11EdgeS002G028082P00LogH0_exact q11EdgeS002G028082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00LogDown = N3.frac (633617326319) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082P00LogUp = N3.frac (1267234652639) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P00LogY = N3.frac (83861512431) (1183373140207) := rfl
  have hBridge7 : q11EdgeS002G028082P00LogH0 = N3.frac (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268) (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865) := rfl
  have hBridge8 : q11EdgeS002G028082P00LogP6 = N3.frac (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561) (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (633617326319 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633617326318 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1183373140207 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183373140206 rfl
  have hInt15 : (0 : Int) * 1183373140207 ≤ (83861512431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83861512431 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83861512431 : Int) * (2076856117959625984389869353891662142987926612915755232118532319575411343683229412917808547222220414581703121866823418928268 : Int) * (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) = (174168295153669576846021640771851563031434107131950332554061588583548623040229556737631633464154287816865470019586120072934867579299508 : Int) * 1183373140207 * 2073374750388943577495064765010293288536764753382538775226700378081952651985443345362749475949704330677262015276167646360865 := rfl
  have hBridge21 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0) = N3.frac (174168295153669576846021640771851563031434107131950332554061588583548623040229556737631633464154287816865470019586120072934867579299508) (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (174168295153669576846021640771851563031434107131950332554061588583548623040229556737631633464154287816865470019586120072934867579299508 : Int) * (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) = (348336590307339153692043281543703126062868214263900665108123177167097246080459113475263266928308575633730940039172240145869735158599016 : Int) * 1 * 2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) = N3.frac (348336590307339153692043281543703126062868214263900665108123177167097246080459113475263266928308575633730940039172240145869735158599016) (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8924465163792002938351254648752961482667135603695956278804522233358580848514805712365397622587223083646367528987872599233073492886263871284134080804564713007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83861512431 : Int) * (120990782905434313972501818534128439203209588469013264692131322232580105630933036544334531793658539298864401418437191501743261562561 : Int) * (8924465163792002938351254648752961482667135603695956278804522233358580848514805712365397622587223083646367528987872599233073492886263871284134080804564713007 : Int) = (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 1183373140207 * 7541547852126255403229043867164797573624176146127291529158903240631849965518072152206493961051438799522456372033865945463375349363891404503070401 := rfl
  have hBridge31 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) = N3.frac (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791) (8924465163792002938351254648752961482667135603695956278804522233358580848514805712365397622587223083646367528987872599233073492886263871284134080804564713007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1183373140207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (83861512431 : Int) * (83861512431 : Int) * (1400371988963376080002849 : Int) = (7032753267214767529761 : Int) * 1183373140207 * 1183373140207 := rfl
  have hBridge36 : (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) = N3.frac (7032753267214767529761) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082P00LogY ^ 2) = (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogY) := pow_two q11EdgeS002G028082P00LogY
  have hBridge38 : (q11EdgeS002G028082P00LogY ^ 2) = N3.frac (7032753267214767529761) (1400371988963376080002849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1400371988963376080002849 - (7032753267214767529761 : Int) * 1) * (1400371988963376080002849 : Int) = (1393339235696161312473088 : Int) * 1 * 1400371988963376080002849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2)) = N3.frac (1393339235696161312473088) (1400371988963376080002849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8924465163792002938351254648752961482667135603695956278804522233358580848514805712365397622587223083646367528987872599233073492886263871284134080804564713007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1400371988963376080002849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8879645957157297794196193780166376506519952731222631258822517298921925926203577649051858478085405146850782172174020732894786595587240356372992576775503478784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1393339235696161312473088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 1400371988963376080002849 * (8879645957157297794196193780166376506519952731222631258822517298921925926203577649051858478085405146850782172174020732894786595587240356372992576775503478784 : Int) = (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 8924465163792002938351254648752961482667135603695956278804522233358580848514805712365397622587223083646367528987872599233073492886263871284134080804564713007 * (1393339235696161312473088 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))) = N3.frac (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791) (8879645957157297794196193780166376506519952731222631258822517298921925926203577649051858478085405146850782172174020732894786595587240356372992576775503478784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8879645957157297794196193780166376506519952731222631258822517298921925926203577649051858478085405146850782172174020732894786595587240356372992576775503478784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * (4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 : Int) = (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 1 * 8879645957157297794196193780166376506519952731222631258822517298921925926203577649051858478085405146850782172174020732894786595587240356372992576775503478784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2)))) = N3.frac (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791) (4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G028082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G028082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1267234652639 : Int) * 549755813888 - (633617326319 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267234652638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (633617326319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1267234652638 : Int) = (1 : Int) * 1099511627776 * (633617326319 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) / q11EdgeS002G028082P00LogDown) = N3.frac (1) (1267234652638) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((348336590307339153692043281543703126062868214263900665108123177167097246080459113475263266928308575633730940039172240145869735158599016 : Int) * 4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 - (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055) * (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) = (242675519251913498199821096102489762875303082144281031556188149852588533396897237246961638722431551425988637247086717917754064902198739064728635973982648761169 : Int) * 2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 * 4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) = N3.frac (242675519251913498199821096102489762875303082144281031556188149852588533396897237246961638722431551425988637247086717917754064902198739064728635973982648761169) (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((242675519251913498199821096102489762875303082144281031556188149852588533396897237246961638722431551425988637247086717917754064902198739064728635973982648761169 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) * (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Int) = (249129545182031744394528474908891207106173916708817600855704051578343247026166631049877576656551194605606901881380441220612105773076279325855146944800618642984037235933466753 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogK : Rat) * L2.lo)) = N3.frac (249129545182031744394528474908891207106173916708817600855704051578343247026166631049877576656551194605606901881380441220612105773076279325855146944800618642984037235933466753) (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((348336590307339153692043281543703126062868214263900665108123177167097246080459113475263266928308575633730940039172240145869735158599016 : Int) * 4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 + (10146470044660502018658918247169918301990588638492550155283064267291983201571783942291287620636460320381019023735644567716170087699193785695791 : Int) * 2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055) * (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) = (242675519251921310981755484689044130242353402981373564309439789116208101356383052074026848996067115717456527321533411302402341348515880515696164353197634520239 : Int) * 2453575989193668955913679446015071307533808022378730835561960164721954465374305524855008058878045237386738674070279712002633090962799055 * 4439822978578648897098096890083188253259976365611315629411258649460962963101788824525929239042702573425391086087010366447393297793620178186496288387751739392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) = N3.frac (242675519251921310981755484689044130242353402981373564309439789116208101356383052074026848996067115717456527321533411302402341348515880515696164353197634520239) (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267234652638 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((242675519251921310981755484689044130242353402981373564309439789116208101356383052074026848996067115717456527321533411302402341348515880515696164353197634520239 : Int) * 1267234652638 + (1 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) * (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) = (242675519253270178646630704858759294276870155466361169284858552004492949060592404696360776244446555686057826105147439988383813933299702313017459085209756796079 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 * 1267234652638 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) / q11EdgeS002G028082P00LogDown)) = N3.frac (242675519253270178646630704858759294276870155466361169284858552004492949060592404696360776244446555686057826105147439988383813933299702313017459085209756796079) (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((242675519253270178646630704858759294276870155466361169284858552004492949060592404696360776244446555686057826105147439988383813933299702313017459085209756796079 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920) * (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Int) = (249129545182161127524623792029421821105763131789788764861334600432544099296134839039521062584476626968635824379332292402802743377540615838463991315692971278569212000762965887 : Int) * 1709331846752779825382767302682027477505090900760356517323334580042470740794188697442482757031440490768775568143498991082246419650543768601801071029284419665920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) / q11EdgeS002G028082P00LogDown)) + ((q11EdgeS002G028082P00LogK : Rat) * L2.hi)) = N3.frac (249129545182161127524623792029421821105763131789788764861334600432544099296134839039521062584476626968635824379332292402802743377540615838463991315692971278569212000762965887) (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1680345514061 : Int) * 163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 ≤ (249129545182031744394528474908891207106173916708817600855704051578343247026166631049877576656551194605606901881380441220612105773076279325855146944800618642984037235933466753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22577974986151078235897867370716042139615953369909357299596238785683776803683457431568071279953452586282902872957966746732560668124424982756146084451271265401788425807331328 rfl
  have hInt114 : (249129545182031744394528474908891207106173916708817600855704051578343247026166631049877576656551194605606901881380441220612105773076279325855146944800618642984037235933466753 : Int) * 1099511627776 < ((1680345514061 : Int)+1) * 163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140436613060187940145484817592703631542128708033780648701240570376691743978233036694034913819022729470981002475199819725802231244959964570485685793188920734598211574192668671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogK : Rat) * L2.lo))) = N3.frac (1680345514061) 1099511627776 := root129_rdn_cert (1680345514061 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1680345514063 : Int)-1) * 163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 < (249129545182161127524623792029421821105763131789788764861334600432544099296134839039521062584476626968635824379332292402802743377540615838463991315692971278569212000762965887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1821642917668161084051769936368037470643470714524551253430204622557222484404725834207038403498008019406916927738074306097652273421658043619634229270327236522376352929677311 rfl
  have hInt118 : (249129545182161127524623792029421821105763131789788764861334600432544099296134839039521062584476626968635824379332292402802743377540615838463991315692971278569212000762965887 : Int) * 1099511627776 ≤ (1680345514063 : Int) * 163014588046339018381382684963419673681744661403690006000836809162375520781916494125602985098976182057263905348157786472534791913084389553241831877640192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161192945128670857297330915027051636211101190689165454747406604539818298297511768291395946695478174037856988420419712166437139639662731509622197648369864763477623647070322688 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) / q11EdgeS002G028082P00LogDown)) + ((q11EdgeS002G028082P00LogK : Rat) * L2.hi))) = N3.frac (1680345514063) 1099511627776 := root129_rup_cert (1680345514063 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082P00LogPositive.lo = N3.frac (1680345514061) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G028082P00LogPositive.hi = N3.frac (1680345514063) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1680345514061 : Int) * 1099511627776 = (1680345514061 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogK : Rat) * L2.lo))) = q11EdgeS002G028082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1680345514063 : Int) * 1099511627776 = (1680345514063 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082P00LogY * q11EdgeS002G028082P00LogP6) / ((1 : Rat) - (q11EdgeS002G028082P00LogY ^ 2))))) + ((q11EdgeS002G028082P00LogUp - q11EdgeS002G028082P00LogDown) / q11EdgeS002G028082P00LogDown)) + ((q11EdgeS002G028082P00LogK : Rat) * L2.hi))) = q11EdgeS002G028082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082P00LogValue : QI := ⟨((1680345514061 : Rat) / 1099511627776), ((1680345514063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G028082P00LogValue_exact : logI q11EdgeS002G028082P00LogArgument = q11EdgeS002G028082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P00LogArgument q11EdgeS002G028082P00LogK q11EdgeS002G028082P00LogPositive q11EdgeS002G028082P00LogValue q11EdgeS002G028082P00LogK_exact q11EdgeS002G028082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00LogArgument = N3.frac (28531162728200970998156507270404187709361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (28531162728200970998156507270404187709361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28531162728200970998156507270404187709360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P00LogPositive.lo = N3.frac (1680345514061) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082P00LogPositive.hi = N3.frac (1680345514063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G028082P00LogValue.lo = N3.frac (1680345514061) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082P00LogValue.hi = N3.frac (1680345514063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1680345514061 : Int) * 1099511627776 = (1680345514061 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082P00LogPositive.lo = q11EdgeS002G028082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1680345514063 : Int) * 1099511627776 = (1680345514063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G028082P00LogPositive.hi = q11EdgeS002G028082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P00AtanMagnitude : Rat := ((168251222198706588231 : Rat) / 14922766393750000000)
def q11EdgeS002G028082P00AtanReduced : Rat := ((14922766393750000000 : Rat) / 168251222198706588231)
def q11EdgeS002G028082P00AtanRatio : Rat := ((14922766393750000000 : Rat) / 168251222198706588231)
def q11EdgeS002G028082P00AtanDown : Rat := ((24379845439 : Rat) / 274877906944)
def q11EdgeS002G028082P00AtanUp : Rat := ((97519381757 : Rat) / 1099511627776)
def q11EdgeS002G028082P00AtanIndex : Nat := 0
theorem q11EdgeS002G028082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P00AtanArgument = q11EdgeS002G028082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P00AtanArgument = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (168251222198706588231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168251222198706588231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P00AtanMagnitude = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168251222198706588231 : Int) * 14922766393750000000 = (168251222198706588231 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082P00AtanArgument = q11EdgeS002G028082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P00AtanMagnitude = q11EdgeS002G028082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P00AtanMagnitude = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (168251222198706588231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153328455804956588230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (168251222198706588231 : Int) = (14922766393750000000 : Int) * 1 * (168251222198706588231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P00AtanMagnitude) = N3.frac (14922766393750000000) (168251222198706588231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P00AtanReduced = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hInt14 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 168251222198706588231 = (14922766393750000000 : Int) * 168251222198706588231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P00AtanMagnitude) = q11EdgeS002G028082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P00AtanIndex_exact : atIdx q11EdgeS002G028082P00AtanReduced = q11EdgeS002G028082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P00AtanReduced = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168251222198706588231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168251222198706588230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 168251222198706588231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48869091048706588230 rfl
  have hBridge13 : q11EdgeS002G028082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082P00AtanIndex]
theorem q11EdgeS002G028082P00AtanRatio_exact : (q11EdgeS002G028082P00AtanReduced - (q11EdgeS002G028082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P00AtanReduced * ((q11EdgeS002G028082P00AtanIndex : Rat) / 4)) = q11EdgeS002G028082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P00AtanReduced = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 168251222198706588231) * (168251222198706588231 : Int) = (14922766393750000000 : Int) * 168251222198706588231 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082P00AtanReduced - ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (168251222198706588231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168251222198706588231 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082P00AtanReduced * ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P00AtanReduced * ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (168251222198706588231 : Int) = (14922766393750000000 : Int) * 168251222198706588231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P00AtanReduced - ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P00AtanReduced * ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (168251222198706588231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P00AtanRatio = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hInt35 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168251222198706588231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 168251222198706588231 = (14922766393750000000 : Int) * 168251222198706588231 := rfl
  have hBridge38 : ((q11EdgeS002G028082P00AtanReduced - ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P00AtanReduced * ((q11EdgeS002G028082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P00AtanDown_exact : rdn q11EdgeS002G028082P00AtanRatio = q11EdgeS002G028082P00AtanDown := by
  have hBridge1 : q11EdgeS002G028082P00AtanRatio = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hInt2 : 0 < (168251222198706588231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97519381756 : Int) * 168251222198706588231 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3802385668814286364 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((97519381756 : Int)+1) * 168251222198706588231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164448836529892301866 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P00AtanRatio) = N3.frac (97519381756) 1099511627776 := root129_rdn_cert (97519381756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97519381756 : Int) * 274877906944 = (24379845439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P00AtanRatio) = q11EdgeS002G028082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P00AtanUp_exact : rup q11EdgeS002G028082P00AtanRatio = q11EdgeS002G028082P00AtanUp := by
  have hBridge1 : q11EdgeS002G028082P00AtanRatio = N3.frac (14922766393750000000) (168251222198706588231) := rfl
  have hInt2 : 0 < (168251222198706588231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97519381757 : Int)-1) * 168251222198706588231 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3802385668814286363 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (97519381757 : Int) * 168251222198706588231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164448836529892301867 rfl
  have hBridge5 : (rup q11EdgeS002G028082P00AtanRatio) = N3.frac (97519381757) 1099511627776 := root129_rup_cert (97519381757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P00AtanUp = N3.frac (97519381757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97519381757 : Int) * 1099511627776 = (97519381757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P00AtanRatio) = q11EdgeS002G028082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P00AtanH0 : Rat := ((8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G028082P00AtanH1 : Rat := ((37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G028082P00AtanH2 : Rat := ((297262419894981194380159611239955283306495919727272010202667505355128133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G028082P00AtanH3 : Rat := ((561754285047564614920046425405340189390010387775 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G028082P00AtanH4 : Rat := ((825787109212391795686007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G028082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P00AtanP1 : Rat := ((594376863629529102721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G028082P00AtanP2 : Rat := ((353283856018075835881332379618707369603841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G028082P00AtanP3 : Rat := ((209983750310970055512123416977399651635441164823359133965151361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G028082P00AtanP4 : Rat := ((124809482923000538001487258821514361663561279798651407862839761337581914173281953281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G028082P00AtanP5 : Rat := ((74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G028082P00AtanP6 : Rat := ((44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G028082P00AtanH6_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 6 0 = q11EdgeS002G028082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P00AtanH5_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 5 1 = q11EdgeS002G028082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-594376863629529102721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH6)) = q11EdgeS002G028082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 5 0 q11EdgeS002G028082P00AtanH6 q11EdgeS002G028082P00AtanH5 q11EdgeS002G028082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9541f2ee8cc726e4 : q11EdgeS002G028082P00AtanH4 = N3.frac (825787109212391795686007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanH4_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 4 2 = q11EdgeS002G028082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH4 = N3.frac (825787109212391795686007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9541f2ee8cc726e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-594376863629529102721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-594376863629529102721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH5) = N3.frac (-594376863629529102721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-594376863629529102721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825787109212391795686007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH5)) = N3.frac (825787109212391795686007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825787109212391795686007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825787109212391795686007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH5)) = q11EdgeS002G028082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 4 1 q11EdgeS002G028082P00AtanH5 q11EdgeS002G028082P00AtanH4 q11EdgeS002G028082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5acd9a783a4a588 : q11EdgeS002G028082P00AtanH3 = N3.frac (561754285047564614920046425405340189390010387775) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanH3_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 3 3 = q11EdgeS002G028082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH3 = N3.frac (561754285047564614920046425405340189390010387775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a5acd9a783a4a588
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH4 = N3.frac (825787109212391795686007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9541f2ee8cc726e4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-594376863629529102721 : Int) * (825787109212391795686007 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-490828751999356854147831213808554945365325047 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH4) = N3.frac (-490828751999356854147831213808554945365325047) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-490828751999356854147831213808554945365325047 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561754285047564614920046425405340189390010387775 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH4)) = N3.frac (561754285047564614920046425405340189390010387775) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561754285047564614920046425405340189390010387775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561754285047564614920046425405340189390010387775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH4)) = q11EdgeS002G028082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 3 2 q11EdgeS002G028082P00AtanH4 q11EdgeS002G028082P00AtanH3 q11EdgeS002G028082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e902e26f36754de : q11EdgeS002G028082P00AtanH2 = N3.frac (297262419894981194380159611239955283306495919727272010202667505355128133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanH2_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 2 4 = q11EdgeS002G028082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH2 = N3.frac (297262419894981194380159611239955283306495919727272010202667505355128133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e902e26f36754de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH3 = N3.frac (561754285047564614920046425405340189390010387775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a5acd9a783a4a588
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-594376863629529102721 : Int) * (561754285047564614920046425405340189390010387775 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-333893750077019932621650408983676320558547525971571493561865017635775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH3) = N3.frac (-333893750077019932621650408983676320558547525971571493561865017635775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-333893750077019932621650408983676320558547525971571493561865017635775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297262419894981194380159611239955283306495919727272010202667505355128133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH3)) = N3.frac (297262419894981194380159611239955283306495919727272010202667505355128133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297262419894981194380159611239955283306495919727272010202667505355128133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297262419894981194380159611239955283306495919727272010202667505355128133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH3)) = q11EdgeS002G028082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 2 3 q11EdgeS002G028082P00AtanH3 q11EdgeS002G028082P00AtanH2 q11EdgeS002G028082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ff89c4c385c9d23 : q11EdgeS002G028082P00AtanH1 = N3.frac (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanH1_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 1 5 = q11EdgeS002G028082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH1 = N3.frac (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3ff89c4c385c9d23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH2 = N3.frac (297262419894981194380159611239955283306495919727272010202667505355128133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e902e26f36754de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-594376863629529102721 : Int) * (297262419894981194380159611239955283306495919727272010202667505355128133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-176685904812103056228833149517414929380644548013897479348522697680999992662504055023473949893 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH2) = N3.frac (-176685904812103056228833149517414929380644548013897479348522697680999992662504055023473949893) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-176685904812103056228833149517414929380644548013897479348522697680999992662504055023473949893 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH2)) = N3.frac (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH2)) = q11EdgeS002G028082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 1 4 q11EdgeS002G028082P00AtanH2 q11EdgeS002G028082P00AtanH1 q11EdgeS002G028082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_745f69396ccb44dc : q11EdgeS002G028082P00AtanH0 = N3.frac (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanH0_exact : hsum (-q11EdgeS002G028082P00AtanDown ^ 2) 0 6 = q11EdgeS002G028082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge8 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (-594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P00AtanH0 = N3.frac (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_745f69396ccb44dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P00AtanH1 = N3.frac (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3ff89c4c385c9d23
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-594376863629529102721 : Int) * (37467738937849199818012043172287893486850491366932604432407352806387966426963958275245709558587 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-22269957157168791429419049464006004695814638808154193197457217137608154151976453875481928434863970056803247090615227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH1) = N3.frac (-22269957157168791429419049464006004695814638808154193197457217137608154151976453875481928434863970056803247090615227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-22269957157168791429419049464006004695814638808154193197457217137608154151976453875481928434863970056803247090615227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH1)) = N3.frac (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P00AtanDown ^ 2)) * q11EdgeS002G028082P00AtanH1)) = q11EdgeS002G028082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P00AtanDown ^ 2) 0 5 q11EdgeS002G028082P00AtanH1 q11EdgeS002G028082P00AtanH0 q11EdgeS002G028082P00AtanH1_exact hBridge33
theorem q11EdgeS002G028082P00AtanP0_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c8b21b987acf7bd4 : q11EdgeS002G028082P00AtanP1 = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP1_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP1 = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c8b21b987acf7bd4
  have hBridge2 : q11EdgeS002G028082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP0 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (594376863629529102721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (594376863629529102721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP0 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 0 q11EdgeS002G028082P00AtanP0 q11EdgeS002G028082P00AtanP1 q11EdgeS002G028082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13bfa49adda88ba1 : q11EdgeS002G028082P00AtanP2 = N3.frac (353283856018075835881332379618707369603841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP2_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP2 = N3.frac (353283856018075835881332379618707369603841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13bfa49adda88ba1
  have hBridge2 : q11EdgeS002G028082P00AtanP1 = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c8b21b987acf7bd4
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (594376863629529102721 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (353283856018075835881332379618707369603841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP1 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (353283856018075835881332379618707369603841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (353283856018075835881332379618707369603841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (353283856018075835881332379618707369603841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP1 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 1 q11EdgeS002G028082P00AtanP1 q11EdgeS002G028082P00AtanP2 q11EdgeS002G028082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_415383de24ffbbc3 : q11EdgeS002G028082P00AtanP3 = N3.frac (209983750310970055512123416977399651635441164823359133965151361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP3_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP3 = N3.frac (209983750310970055512123416977399651635441164823359133965151361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_415383de24ffbbc3
  have hBridge2 : q11EdgeS002G028082P00AtanP2 = N3.frac (353283856018075835881332379618707369603841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13bfa49adda88ba1
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (353283856018075835881332379618707369603841 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (209983750310970055512123416977399651635441164823359133965151361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP2 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (209983750310970055512123416977399651635441164823359133965151361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209983750310970055512123416977399651635441164823359133965151361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (209983750310970055512123416977399651635441164823359133965151361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP2 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 2 q11EdgeS002G028082P00AtanP2 q11EdgeS002G028082P00AtanP3 q11EdgeS002G028082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7aab86d0779a5ab4 : q11EdgeS002G028082P00AtanP4 = N3.frac (124809482923000538001487258821514361663561279798651407862839761337581914173281953281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP4_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP4 = N3.frac (124809482923000538001487258821514361663561279798651407862839761337581914173281953281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7aab86d0779a5ab4
  have hBridge2 : q11EdgeS002G028082P00AtanP3 = N3.frac (209983750310970055512123416977399651635441164823359133965151361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_415383de24ffbbc3
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209983750310970055512123416977399651635441164823359133965151361 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (124809482923000538001487258821514361663561279798651407862839761337581914173281953281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP3 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (124809482923000538001487258821514361663561279798651407862839761337581914173281953281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124809482923000538001487258821514361663561279798651407862839761337581914173281953281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (124809482923000538001487258821514361663561279798651407862839761337581914173281953281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP3 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 3 q11EdgeS002G028082P00AtanP3 q11EdgeS002G028082P00AtanP4 q11EdgeS002G028082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb21d3647cd6aec2 : q11EdgeS002G028082P00AtanP5 = N3.frac (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP5_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP5 = N3.frac (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb21d3647cd6aec2
  have hBridge2 : q11EdgeS002G028082P00AtanP4 = N3.frac (124809482923000538001487258821514361663561279798651407862839761337581914173281953281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7aab86d0779a5ab4
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124809482923000538001487258821514361663561279798651407862839761337581914173281953281 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP4 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP4 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 4 q11EdgeS002G028082P00AtanP4 q11EdgeS002G028082P00AtanP5 q11EdgeS002G028082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d50dadfec8a7dfea : q11EdgeS002G028082P00AtanP6 = N3.frac (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanP6_exact : (q11EdgeS002G028082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P00AtanP6 = N3.frac (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d50dadfec8a7dfea
  have hBridge2 : q11EdgeS002G028082P00AtanP5 = N3.frac (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bb21d3647cd6aec2
  have hBridge3 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24379845439 : Int) * (24379845439 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (594376863629529102721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P00AtanDown ^ 2) = (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanDown) := pow_two q11EdgeS002G028082P00AtanDown
  have hBridge10 : (q11EdgeS002G028082P00AtanDown ^ 2) = N3.frac (594376863629529102721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74183869010996332120224787253877319804456842883464508789091675953257541345700295011017158063730171977601 : Int) * (594376863629529102721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P00AtanP5 * (q11EdgeS002G028082P00AtanDown ^ 2)) = N3.frac (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P00AtanP5 * (q11EdgeS002G028082P00AtanDown ^ 2)) = q11EdgeS002G028082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P00AtanDown ^ 2) 5 q11EdgeS002G028082P00AtanP5 q11EdgeS002G028082P00AtanP6 q11EdgeS002G028082P00AtanP5_exact hBridge19
def q11EdgeS002G028082P00AtanSeries : QI := ⟨((203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Rat) / (45045 * 2 ^ 494)), ((203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G028082P00AtanShifted : QI := ⟨((203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Rat) / (45045 * 2 ^ 494)), ((203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G028082P00AtanPositive : QI := ⟨((65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Rat) / (859165191650390625 * 2 ^ 494)), ((65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G028082P00AtanValue : QI := ⟨((814921978347 : Rat) / 549755813888), ((203730494587 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8c53ce6525c55532 : q11EdgeS002G028082P00AtanSeries.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5047958c478a84ad : q11EdgeS002G028082P00AtanSeries.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanSeries_exact : atser q11EdgeS002G028082P00AtanRatio = q11EdgeS002G028082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P00AtanRatio q11EdgeS002G028082P00AtanDown q11EdgeS002G028082P00AtanUp q11EdgeS002G028082P00AtanH0 q11EdgeS002G028082P00AtanP6 q11EdgeS002G028082P00AtanSeries
    q11EdgeS002G028082P00AtanDown_exact q11EdgeS002G028082P00AtanUp_exact q11EdgeS002G028082P00AtanH0_exact q11EdgeS002G028082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00AtanDown = N3.frac (24379845439) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G028082P00AtanUp = N3.frac (97519381757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P00AtanH0 = N3.frac (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_745f69396ccb44dc
  have hBridge7 : q11EdgeS002G028082P00AtanP6 = N3.frac (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_d50dadfec8a7dfea
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24379845439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24379845439 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24379845439 : Int) * (8510727009749510612979760572223345359966766396952019100830095073219355966987888219158920107388650573405382127060204613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (207490209071215714850336709986031356463507582934309146377213474484763286618287101168103430796284582882401940148460847912654810107 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) = N3.frac (207490209071215714850336709986031356463507582934309146377213474484763286618287101168103430796284582882401940148460847912654810107) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24379845439 : Int) * (44093175394659816884990066544669207748977338456669588783092125558355653051614452227208194438765718023892473544977175640152321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) = N3.frac (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat)) = N3.frac (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((207490209071215714850336709986031356463507582934309146377213474484763286618287101168103430796284582882401940148460847912654810107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) - ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat))) = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((207490209071215714850336709986031356463507582934309146377213474484763286618287101168103430796284582882401940148460847912654810107 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1074984801036524161640100261409360074302648621887195373223474117610692396390269034717985090891367555354355014181939956889669468397113919 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (203807720239040781304096276960770598981150344482101407558071778177733303637941036361990188936911783053602815441730623197764487208193852446762333649827511 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) + ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat))) = N3.frac (203807720239040781304096276960770598981150344482101407558071778177733303637941036361990188936911783053602815441730623197764487208193852446762333649827511) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97519381757 : Int) * 274877906944 - (24379845439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G028082P00AtanUp - q11EdgeS002G028082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((203807720239040781304096276960770598981150344482101407558071778177733303637941036361990188936911783053602815441730623197764487208193852446762333649827511 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) + ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P00AtanUp - q11EdgeS002G028082P00AtanDown)) = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082P00AtanSeries.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c53ce6525c55532
  have hBridge52 : q11EdgeS002G028082P00AtanSeries.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5047958c478a84ad
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) - ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat))) = q11EdgeS002G028082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanH0) + ((q11EdgeS002G028082P00AtanDown * q11EdgeS002G028082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P00AtanUp - q11EdgeS002G028082P00AtanDown)) = q11EdgeS002G028082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_081c870396cb7236 : q11EdgeS002G028082P00AtanShifted.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa34bfa480ef8c8e : q11EdgeS002G028082P00AtanShifted.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanShifted_exact : atanS q11EdgeS002G028082P00AtanReduced = q11EdgeS002G028082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P00AtanReduced q11EdgeS002G028082P00AtanRatio q11EdgeS002G028082P00AtanIndex q11EdgeS002G028082P00AtanSeries q11EdgeS002G028082P00AtanShifted
    q11EdgeS002G028082P00AtanIndex_exact q11EdgeS002G028082P00AtanRatio_exact q11EdgeS002G028082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00AtanSeries.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8c53ce6525c55532
  have hBridge5 : q11EdgeS002G028082P00AtanSeries.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5047958c478a84ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082P00AtanSeries.lo) = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082P00AtanSeries.hi) = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082P00AtanShifted.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_081c870396cb7236
  have hBridge17 : q11EdgeS002G028082P00AtanShifted.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa34bfa480ef8c8e
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082P00AtanSeries.lo) = q11EdgeS002G028082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082P00AtanSeries.hi) = q11EdgeS002G028082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c7b6adee35ec203 : q11EdgeS002G028082P00AtanPositive.lo = N3.frac (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_356ce15e7bc8b44f : q11EdgeS002G028082P00AtanPositive.hi = N3.frac (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G028082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P00AtanPositive_exact : atanP q11EdgeS002G028082P00AtanMagnitude = q11EdgeS002G028082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P00AtanMagnitude q11EdgeS002G028082P00AtanReduced q11EdgeS002G028082P00AtanShifted q11EdgeS002G028082P00AtanPositive
    q11EdgeS002G028082P00AtanReduced_exact q11EdgeS002G028082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00AtanMagnitude = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (168251222198706588231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153328455804956588230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P00AtanShifted.lo = N3.frac (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_081c870396cb7236
  have hBridge24 : q11EdgeS002G028082P00AtanShifted.hi = N3.frac (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa34bfa480ef8c8e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (203807720241136170125593596153397433600434514994098833163970033667357606103354917752906541542110392709884510149614434256052759847234880679105434269316791 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P00AtanShifted.hi) = N3.frac (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (203807720239033331659425093848330433086338777616786490203122099913796864962305994263683204372501187416922938264572017517516206364292607037346341650368841 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P00AtanShifted.lo) = N3.frac (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P00AtanPositive.lo = N3.frac (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c7b6adee35ec203
  have hBridge46 : q11EdgeS002G028082P00AtanPositive.hi = N3.frac (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_356ce15e7bc8b44f
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P00AtanShifted.hi) = q11EdgeS002G028082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P00AtanShifted.lo) = q11EdgeS002G028082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P00AtanValue_exact : atanI q11EdgeS002G028082P00AtanArgument = q11EdgeS002G028082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P00AtanArgument q11EdgeS002G028082P00AtanMagnitude q11EdgeS002G028082P00AtanPositive q11EdgeS002G028082P00AtanValue
    q11EdgeS002G028082P00AtanMagnitude_exact q11EdgeS002G028082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00AtanArgument = N3.frac (168251222198706588231) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (168251222198706588231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168251222198706588231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P00AtanPositive.lo = N3.frac (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7c7b6adee35ec203
  have hBridge10 : q11EdgeS002G028082P00AtanPositive.hi = N3.frac (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_356ce15e7bc8b44f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1629843956694 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36659826689773448529056766291249264562361551911472303550167300280270140702590016090629239866342517906192379355748747215810655843702756031363264490651384978296052645888 rfl
  have hInt13 : (65138946678987817290929465331088468080421244853644651250953597161774422154197782811492693668098392600248503568888666376982604123465504822316256143614612465332403539813 : Int) * 1099511627776 < ((1629843956694 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7283661888034010865500748463761103013402699131135079415598551359206381164640090896345506512562168294087121929364928199291048551445225472268560814948615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P00AtanPositive.lo) = N3.frac (1629843956694) 1099511627776 := root129_rdn_cert (1629843956694 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1629843956696 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36816057303569941876963668697732717727323583044069793611309346574947068861055653316722503900903466828888887511308167920106607636461358028356404866346226466087675887615 rfl
  have hInt17 : (65138946679027925751883903048045708359611739820633210606853962563593155578217150924083526769713771446587826227423555727832187235568530506096459272732761697496558760091 : Int) * 1099511627776 ≤ (1629843956696 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7127431274237517517593846057277649848440667998537589354456505064529453006174453670252242478001219371390613773805507494995096758686623475275420439253773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G028082P00AtanPositive.hi) = N3.frac (1629843956696) 1099511627776 := root129_rup_cert (1629843956696 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P00AtanValue.lo = N3.frac (814921978347) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G028082P00AtanValue.hi = N3.frac (203730494587) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629843956694 : Int) * 549755813888 = (814921978347 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P00AtanPositive.lo) = q11EdgeS002G028082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629843956696 : Int) * 137438953472 = (203730494587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P00AtanPositive.hi) = q11EdgeS002G028082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P00 : EV := ⟨⟨((-245489485951 : Rat) / 1099511627776), ((-245489485947 : Rat) / 1099511627776)⟩, ⟨((1680345514061 : Rat) / 2199023255552), ((1680345514063 : Rat) / 2199023255552)⟩, ⟨((814921978347 : Rat) / 549755813888), ((203730494587 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G028082P00AtU_exact : edge q11EdgeS002G028082P00U q11EdgeS002G028082Y = q11EdgeS002G028082P00 := by
  refine q11Edge082_exact q11EdgeS002G028082P00U q11EdgeS002G028082Y q11EdgeS002G028082P00LogArgument q11EdgeS002G028082P00AtanArgument q11EdgeS002G028082P00LogValue q11EdgeS002G028082P00AtanValue q11EdgeS002G028082P00
    q11EdgeS002G028082P00LogArgument_exact q11EdgeS002G028082P00AtanArgument_exact q11EdgeS002G028082P00LogValue_exact q11EdgeS002G028082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P00U = N3.frac (168251222198706588231) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (168251222198706588231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168251222198706588231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P00LogValue.lo = N3.frac (1680345514061) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082P00LogValue.hi = N3.frac (1680345514063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1680345514061 : Int) * (2199023255552 : Int) = (1680345514061 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) = N3.frac (1680345514061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1680345514063 : Int) * (2199023255552 : Int) = (1680345514063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) = N3.frac (1680345514063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P00AtanValue.lo = N3.frac (814921978347) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G028082P00AtanValue.hi = N3.frac (203730494587) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1680345514061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-518677741491 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) - (1 : Rat)) = N3.frac (-518677741491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168251222198706588231 : Int) * (-518677741491 : Int) * (172993965937384574974102077440000 : Int) = (-87268163933125536405037200992421 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) - (1 : Rat))) = N3.frac (-87268163933125536405037200992421) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (814921978347 : Int) * (540606143554326796794068992 : Int) = (152011128900060959701640625 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.lo) = N3.frac (152011128900060959701640625) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-87268163933125536405037200992421 : Int) * 540606143554326796794068992 + (152011128900060959701640625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-38624602685106029300512200992421 : Int) * 172993965937384574974102077440000 * 540606143554326796794068992 := rfl
  have hBridge57 : ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.lo)) = N3.frac (-38624602685106029300512200992421) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1680345514063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-518677741489 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) - (1 : Rat)) = N3.frac (-518677741489) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168251222198706588231 : Int) * (-518677741489 : Int) * (172993965937384574974102077440000 : Int) = (-87268163932789033960639787815959 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) - (1 : Rat))) = N3.frac (-87268163932789033960639787815959) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (203730494587 : Int) * (135151535888581699198517248 : Int) = (38002782225061873570390625 : Int) * 15733709545873769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.hi) = N3.frac (38002782225061873570390625) (135151535888581699198517248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135151535888581699198517248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-87268163932789033960639787815959 : Int) * 135151535888581699198517248 + (38002782225061873570390625 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-38624602684709835790539787815959 : Int) * 172993965937384574974102077440000 * 135151535888581699198517248 := rfl
  have hBridge77 : ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.hi)) = N3.frac (-38624602684709835790539787815959) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-245489485951 : Int) * 172993965937384574974102077440000 ≤ (-38624602685106029300512200992421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91152536430817344821497696354304 rfl
  have hInt80 : (-38624602685106029300512200992421 : Int) * 1099511627776 < ((-245489485951 : Int)+1) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81841429506567230152604381085695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.lo))) = N3.frac (-245489485951) 1099511627776 := root129_rdn_cert (-245489485951 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-245489485947 : Int)-1) * 172993965937384574974102077440000 < (-38624602684709835790539787815959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7790009682718520405755812642815 rfl
  have hInt84 : (-38624602684709835790539787815959 : Int) * 1099511627776 ≤ (-245489485947 : Int) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165203956254666054568346264797184 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.hi))) = N3.frac (-245489485947) 1099511627776 := root129_rup_cert (-245489485947 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P00.g.lo = N3.frac (-245489485951) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-245489485951 : Int) * 1099511627776 = (-245489485951 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.lo))) = q11EdgeS002G028082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P00.g.hi = N3.frac (-245489485947) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-245489485947 : Int) * 1099511627776 = (-245489485947 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P00AtanValue.hi))) = q11EdgeS002G028082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P00.l.lo = N3.frac (1680345514061) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1680345514061 : Int) * 2199023255552 = (1680345514061 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.lo) = q11EdgeS002G028082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P00.l.hi = N3.frac (1680345514063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1680345514063 : Int) * 2199023255552 = (1680345514063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P00LogValue.hi) = q11EdgeS002G028082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P00.a.lo = N3.frac (814921978347) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814921978347 : Int) * 549755813888 = (814921978347 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G028082P00AtanValue.lo = q11EdgeS002G028082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P00.a.hi = N3.frac (203730494587) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203730494587 : Int) * 137438953472 = (203730494587 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G028082P00AtanValue.hi = q11EdgeS002G028082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P00_exact : edge (q11EdgeS002G028082X - pinnedEdge 0) q11EdgeS002G028082Y = q11EdgeS002G028082P00 := by
  rw [q11EdgeS002G028082P00U_exact]
  exact q11EdgeS002G028082P00AtU_exact

end Li2Lean.P0.Q11Data
end
