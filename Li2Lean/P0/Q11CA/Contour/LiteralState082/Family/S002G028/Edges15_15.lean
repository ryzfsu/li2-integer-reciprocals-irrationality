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
def q11EdgeS002G028082E2U : Rat := ((30581263672311109481 : Rat) / 78668547729368845000)
def q11EdgeS002G028082E2LogArgument : Rat := ((1157902644637849545761799437573168089361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082E2AtanArgument : Rat := ((30581263672311109481 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082E2U_exact : q11EdgeS002G028082X - 2 = q11EdgeS002G028082E2U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 1 - (2 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (30581263672311109481 : Int) * 78668547729368845000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082X - (2 : Rat)) = N3.frac (30581263672311109481) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082E2U = N3.frac (30581263672311109481) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30581263672311109481 : Int) * 78668547729368845000 = (30581263672311109481 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - (2 : Rat)) = q11EdgeS002G028082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082E2LogArgument_exact : q11EdgeS002G028082E2U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082E2LogArgument := by
  have hBridge1 : q11EdgeS002G028082E2U = N3.frac (30581263672311109481) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30581263672311109481 : Int) * (30581263672311109481 : Int) * (6188740401847984058415342056634025000000 : Int) = (935213687795415165722736937573168089361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082E2U * q11EdgeS002G028082E2U) = N3.frac (935213687795415165722736937573168089361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2U ^ 2) = (q11EdgeS002G028082E2U * q11EdgeS002G028082E2U) := pow_two q11EdgeS002G028082E2U
  have hBridge8 : (q11EdgeS002G028082E2U ^ 2) = N3.frac (935213687795415165722736937573168089361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((935213687795415165722736937573168089361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082E2U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082E2LogArgument = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 = (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082E2U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082E2AtanArgument_exact : q11EdgeS002G028082E2U / q11EdgeS002G028082Y = q11EdgeS002G028082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G028082E2U = N3.frac (30581263672311109481) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30581263672311109481 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (30581263672311109481 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082E2U / q11EdgeS002G028082Y) = N3.frac (30581263672311109481) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082E2AtanArgument = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30581263672311109481 : Int) * 14922766393750000000 = (30581263672311109481 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082E2U / q11EdgeS002G028082Y) = q11EdgeS002G028082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082E2LogK : Int := -2
def q11EdgeS002G028082E2LogDown : Rat := ((411433454611 : Rat) / 549755813888)
def q11EdgeS002G028082E2LogUp : Rat := ((822866909223 : Rat) / 1099511627776)
def q11EdgeS002G028082E2LogY : Rat := ((-138322359277 : Rat) / 961189268499)
theorem q11EdgeS002G028082E2LogK_exact : logRed q11EdgeS002G028082E2LogArgument = q11EdgeS002G028082E2LogK := by
  have hBridge1 : q11EdgeS002G028082E2LogArgument = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1416316467507205643040753826954762824241 : Int) * 1157902644637849545761799437573168089361 + (-264990365871709911570772578319634288809 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082E2LogArgument.num = (1157902644637849545761799437573168089361 : Int) ∧ q11EdgeS002G028082E2LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (1416316467507205643040753826954762824241) (-264990365871709911570772578319634288809) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1157902644637849545761799437573168089361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1157902644637849545761799437573168089361 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1157902644637849545761799437573168089361 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (773592550230998007301917757079253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1157902644637849545761799437573168089361 : Int) * 8 * (773592550230998007301917757079253125000 : Int) = (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G028082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1157902644637849545761799437573168089361) (773592550230998007301917757079253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (773592550230998007301917757079253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 773592550230998007301917757079253124999 rfl
  have hInt42 : (4 : Int) * 773592550230998007301917757079253125000 < (1157902644637849545761799437573168089361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379337732989556608077727284402491768082 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G028082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G028082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1157902644637849545761799437573168089361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G028082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G028082E2LogDown_exact : rdn (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK) = q11EdgeS002G028082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G028082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G028082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G028082E2LogArgument = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := rfl
  have hInt11 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1157902644637849545761799437573168089361 : Int) * 4 * (1547185100461996014603835514158506250000 : Int) = (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK) = N3.frac (1157902644637849545761799437573168089361) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1547185100461996014603835514158506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (822866909222 : Int) * 1547185100461996014603835514158506250000 ≤ (1157902644637849545761799437573168089361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405007270798197242828082896703300191136 rfl
  have hInt19 : (1157902644637849545761799437573168089361 : Int) * 1099511627776 < ((822866909222 : Int)+1) * 1547185100461996014603835514158506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142177829663798771775752617455206058863 rfl
  have hBridge20 : (rdn (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK)) = N3.frac (822866909222) 1099511627776 := root129_rdn_cert (822866909222 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G028082E2LogDown = N3.frac (411433454611) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (822866909222 : Int) * 549755813888 = (411433454611 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK)) = q11EdgeS002G028082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G028082E2LogUp_exact : rup (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK) = q11EdgeS002G028082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G028082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G028082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G028082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G028082E2LogArgument = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := rfl
  have hInt18 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1547185100461996014603835514158506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1157902644637849545761799437573168089361 : Int) * 4 * (1547185100461996014603835514158506250000 : Int) = (1157902644637849545761799437573168089361 : Int) * 6188740401847984058415342056634025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK) = N3.frac (1157902644637849545761799437573168089361) (1547185100461996014603835514158506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1547185100461996014603835514158506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((822866909223 : Int)-1) * 1547185100461996014603835514158506250000 < (1157902644637849545761799437573168089361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405007270798197242828082896703300191135 rfl
  have hInt26 : (1157902644637849545761799437573168089361 : Int) * 1099511627776 ≤ (822866909223 : Int) * 1547185100461996014603835514158506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1142177829663798771775752617455206058864 rfl
  have hBridge27 : (rup (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK)) = N3.frac (822866909223) 1099511627776 := root129_rup_cert (822866909223 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G028082E2LogUp = N3.frac (822866909223) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (822866909223 : Int) * 1099511627776 = (822866909223 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G028082E2LogArgument / pow2z q11EdgeS002G028082E2LogK)) = q11EdgeS002G028082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G028082E2LogY_exact : logCoordinate q11EdgeS002G028082E2LogDown = q11EdgeS002G028082E2LogY := by
  have hBridge1 : q11EdgeS002G028082E2LogDown = N3.frac (411433454611) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((411433454611 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-138322359277 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082E2LogDown - (1 : Rat)) = N3.frac (-138322359277) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((411433454611 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (961189268499 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082E2LogDown + (1 : Rat)) = N3.frac (961189268499) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-138322359277 : Int) * 549755813888 * (961189268499 : Int) = (-138322359277 : Int) * 549755813888 * (961189268499 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082E2LogDown - (1 : Rat)) / (q11EdgeS002G028082E2LogDown + (1 : Rat))) = N3.frac (-138322359277) (961189268499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082E2LogDown = ((q11EdgeS002G028082E2LogDown - (1 : Rat)) / (q11EdgeS002G028082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082E2LogDown = N3.frac (-138322359277) (961189268499) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt23 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-138322359277 : Int) * 961189268499 = (-138322359277 : Int) * 961189268499 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082E2LogDown = q11EdgeS002G028082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082E2LogH0 : Rat := ((260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972 : Rat) / 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385)
def q11EdgeS002G028082E2LogH1 : Rat := ((94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603 : Rat) / 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385)
def q11EdgeS002G028082E2LogH2 : Rat := ((61634673494370066260604374070400898384051480116511354678907251894718669152 : Rat) / 303608698121101078200251028561387727371117963157226306162984919235533515385)
def q11EdgeS002G028082E2LogH3 : Rat := ((9542991563307400099327750911602807451985853351335 : Rat) / 65724361928043897819372320329959674781948324802077)
def q11EdgeS002G028082E2LogH4 : Rat := ((1148325620481963229167508 : Rat) / 10162732908654069850843011)
def q11EdgeS002G028082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082E2LogP1 : Rat := ((19133075075955467962729 : Rat) / 923884809877642713713001)
def q11EdgeS002G028082E2LogP2 : Rat := ((366074561862148336151215436787151505733127441 : Rat) / 853563141922648023628211952337138633531796426001)
def q11EdgeS002G028082E2LogP3 : Rat := ((7004132075505988432196879655829085428855415773581529114617995146489 : Rat) / 788594021093769034286366307951656434730176527681107288735025764248139001)
def q11EdgeS002G028082E2LogP4 : Rat := ((134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481 : Rat) / 728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001)
def q11EdgeS002G028082E2LogP5 : Rat := ((2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649 : Rat) / 673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001)
def q11EdgeS002G028082E2LogP6 : Rat := ((49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121 : Rat) / 621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001)
theorem q11EdgeS002G028082E2LogH6_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 6 0 = q11EdgeS002G028082E2LogH6 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082E2LogH5_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 5 1 = q11EdgeS002G028082E2LogH5 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 923884809877642713713001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH6)) = q11EdgeS002G028082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 5 0 q11EdgeS002G028082E2LogH6 q11EdgeS002G028082E2LogH5 q11EdgeS002G028082E2LogH6_exact hBridge32
theorem q11EdgeS002G028082E2LogH4_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 4 2 = q11EdgeS002G028082E2LogH4 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH4 = N3.frac (1148325620481963229167508) (10162732908654069850843011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (1 : Int) * (10162732908654069850843011 : Int) = (19133075075955467962729 : Int) * 923884809877642713713001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH5) = N3.frac (19133075075955467962729) (10162732908654069850843011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10162732908654069850843011 + (19133075075955467962729 : Int) * 9) * (10162732908654069850843011 : Int) = (1148325620481963229167508 : Int) * 9 * 10162732908654069850843011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH5)) = N3.frac (1148325620481963229167508) (10162732908654069850843011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1148325620481963229167508 : Int) * 10162732908654069850843011 = (1148325620481963229167508 : Int) * 10162732908654069850843011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH5)) = q11EdgeS002G028082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 4 1 q11EdgeS002G028082E2LogH5 q11EdgeS002G028082E2LogH4 q11EdgeS002G028082E2LogH5_exact hBridge32
theorem q11EdgeS002G028082E2LogH3_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 3 3 = q11EdgeS002G028082E2LogH3 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH3 = N3.frac (9542991563307400099327750911602807451985853351335) (65724361928043897819372320329959674781948324802077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH4 = N3.frac (1148325620481963229167508) (10162732908654069850843011) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10162732908654069850843011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9389194561149128259910331475708524968849760686011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (1148325620481963229167508 : Int) * (9389194561149128259910331475708524968849760686011 : Int) = (21971000308324548488202776556326069019441809332 : Int) * 923884809877642713713001 * 10162732908654069850843011 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH4) = N3.frac (21971000308324548488202776556326069019441809332) (9389194561149128259910331475708524968849760686011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9389194561149128259910331475708524968849760686011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65724361928043897819372320329959674781948324802077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9389194561149128259910331475708524968849760686011 + (21971000308324548488202776556326069019441809332 : Int) * 7) * (65724361928043897819372320329959674781948324802077 : Int) = (9542991563307400099327750911602807451985853351335 : Int) * 7 * 9389194561149128259910331475708524968849760686011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH4)) = N3.frac (9542991563307400099327750911602807451985853351335) (65724361928043897819372320329959674781948324802077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65724361928043897819372320329959674781948324802077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65724361928043897819372320329959674781948324802077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9542991563307400099327750911602807451985853351335 : Int) * 65724361928043897819372320329959674781948324802077 = (9542991563307400099327750911602807451985853351335 : Int) * 65724361928043897819372320329959674781948324802077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH4)) = q11EdgeS002G028082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 3 2 q11EdgeS002G028082E2LogH4 q11EdgeS002G028082E2LogH3 q11EdgeS002G028082E2LogH4_exact hBridge32
theorem q11EdgeS002G028082E2LogH2_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 2 4 = q11EdgeS002G028082E2LogH2 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH2 = N3.frac (61634673494370066260604374070400898384051480116511354678907251894718669152) (303608698121101078200251028561387727371117963157226306162984919235533515385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH3 = N3.frac (9542991563307400099327750911602807451985853351335) (65724361928043897819372320329959674781948324802077) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65724361928043897819372320329959674781948324802077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60721739624220215640050205712277545474223592631445261232596983847106703077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (9542991563307400099327750911602807451985853351335 : Int) * (60721739624220215640050205712277545474223592631445261232596983847106703077 : Int) = (182586774029970124110833671624670581965577497013218689262053609522393215 : Int) * 923884809877642713713001 * 65724361928043897819372320329959674781948324802077 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH3) = N3.frac (182586774029970124110833671624670581965577497013218689262053609522393215) (60721739624220215640050205712277545474223592631445261232596983847106703077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60721739624220215640050205712277545474223592631445261232596983847106703077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303608698121101078200251028561387727371117963157226306162984919235533515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60721739624220215640050205712277545474223592631445261232596983847106703077 + (182586774029970124110833671624670581965577497013218689262053609522393215 : Int) * 5) * (303608698121101078200251028561387727371117963157226306162984919235533515385 : Int) = (61634673494370066260604374070400898384051480116511354678907251894718669152 : Int) * 5 * 60721739624220215640050205712277545474223592631445261232596983847106703077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH3)) = N3.frac (61634673494370066260604374070400898384051480116511354678907251894718669152) (303608698121101078200251028561387727371117963157226306162984919235533515385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303608698121101078200251028561387727371117963157226306162984919235533515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303608698121101078200251028561387727371117963157226306162984919235533515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61634673494370066260604374070400898384051480116511354678907251894718669152 : Int) * 303608698121101078200251028561387727371117963157226306162984919235533515385 = (61634673494370066260604374070400898384051480116511354678907251894718669152 : Int) * 303608698121101078200251028561387727371117963157226306162984919235533515385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH3)) = q11EdgeS002G028082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 2 3 q11EdgeS002G028082E2LogH3 q11EdgeS002G028082E2LogH2 q11EdgeS002G028082E2LogH3_exact hBridge32
theorem q11EdgeS002G028082E2LogH1_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 1 5 = q11EdgeS002G028082E2LogH1 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH1 = N3.frac (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603) (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH2 = N3.frac (61634673494370066260604374070400898384051480116511354678907251894718669152) (303608698121101078200251028561387727371117963157226306162984919235533515385) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303608698121101078200251028561387727371117963157226306162984919235533515385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (61634673494370066260604374070400898384051480116511354678907251894718669152 : Int) * (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) = (1179260835249785023514000866623584124614815331333382512093465125073439746805093458409263618035808 : Int) * 923884809877642713713001 * 303608698121101078200251028561387727371117963157226306162984919235533515385 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH2) = N3.frac (1179260835249785023514000866623584124614815331333382512093465125073439746805093458409263618035808) (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 + (1179260835249785023514000866623584124614815331333382512093465125073439746805093458409263618035808 : Int) * 3) * (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) = (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603 : Int) * 3 * 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH2)) = N3.frac (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603) (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603 : Int) * 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 = (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603 : Int) * 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH2)) = q11EdgeS002G028082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 1 4 q11EdgeS002G028082E2LogH2 q11EdgeS002G028082E2LogH1 q11EdgeS002G028082E2LogH2_exact hBridge32
theorem q11EdgeS002G028082E2LogH0_exact : hsum (q11EdgeS002G028082E2LogY ^ 2) 0 6 = q11EdgeS002G028082E2LogH0 := by
  have hBridge1 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt2 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge6 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge8 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082E2LogH0 = N3.frac (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972) (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082E2LogH1 = N3.frac (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603) (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385) := rfl
  have hInt19 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19133075075955467962729 : Int) * (94679082282187148433049815354099552498855944404057849469040620032645948443819499228333687454042603 : Int) * (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) = (1811501989427651876030923442984506478713065759057197438837199512742009078050917108315585194048883711392534537703582143587 : Int) * 923884809877642713713001 * 280499464340812090228607443462427905122723387218173400870841464722717526091043217309773271508020385 := rfl
  have hBridge23 : ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH1) = N3.frac (1811501989427651876030923442984506478713065759057197438837199512742009078050917108315585194048883711392534537703582143587) (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 + (1811501989427651876030923442984506478713065759057197438837199512742009078050917108315585194048883711392534537703582143587 : Int) * 1) * (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) = (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972 : Int) * 1 * 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH1)) = N3.frac (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972) (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972 : Int) * 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 = (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972 : Int) * 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082E2LogY ^ 2) * q11EdgeS002G028082E2LogH1)) = q11EdgeS002G028082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 0 5 q11EdgeS002G028082E2LogH1 q11EdgeS002G028082E2LogH0 q11EdgeS002G028082E2LogH1_exact hBridge32
theorem q11EdgeS002G028082E2LogP0_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082E2LogP0 := by
  have hBridge1 : q11EdgeS002G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082E2LogP1_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082E2LogP1 := by
  have hBridge1 : q11EdgeS002G028082E2LogP1 = N3.frac (19133075075955467962729) (923884809877642713713001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19133075075955467962729 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 1 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP0 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19133075075955467962729 : Int) * 923884809877642713713001 = (19133075075955467962729 : Int) * 923884809877642713713001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP0 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 0 q11EdgeS002G028082E2LogP0 q11EdgeS002G028082E2LogP1 q11EdgeS002G028082E2LogP0_exact hBridge19
theorem q11EdgeS002G028082E2LogP2_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082E2LogP2 := by
  have hBridge1 : q11EdgeS002G028082E2LogP2 = N3.frac (366074561862148336151215436787151505733127441) (853563141922648023628211952337138633531796426001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP1 = N3.frac (19133075075955467962729) (923884809877642713713001) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (853563141922648023628211952337138633531796426001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19133075075955467962729 : Int) * (19133075075955467962729 : Int) * (853563141922648023628211952337138633531796426001 : Int) = (366074561862148336151215436787151505733127441 : Int) * 923884809877642713713001 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP1 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (366074561862148336151215436787151505733127441) (853563141922648023628211952337138633531796426001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (853563141922648023628211952337138633531796426001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (853563141922648023628211952337138633531796426001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366074561862148336151215436787151505733127441 : Int) * 853563141922648023628211952337138633531796426001 = (366074561862148336151215436787151505733127441 : Int) * 853563141922648023628211952337138633531796426001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP1 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 1 q11EdgeS002G028082E2LogP1 q11EdgeS002G028082E2LogP2 q11EdgeS002G028082E2LogP1_exact hBridge19
theorem q11EdgeS002G028082E2LogP3_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082E2LogP3 := by
  have hBridge1 : q11EdgeS002G028082E2LogP3 = N3.frac (7004132075505988432196879655829085428855415773581529114617995146489) (788594021093769034286366307951656434730176527681107288735025764248139001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP2 = N3.frac (366074561862148336151215436787151505733127441) (853563141922648023628211952337138633531796426001) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (853563141922648023628211952337138633531796426001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (788594021093769034286366307951656434730176527681107288735025764248139001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (366074561862148336151215436787151505733127441 : Int) * (19133075075955467962729 : Int) * (788594021093769034286366307951656434730176527681107288735025764248139001 : Int) = (7004132075505988432196879655829085428855415773581529114617995146489 : Int) * 853563141922648023628211952337138633531796426001 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP2 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (7004132075505988432196879655829085428855415773581529114617995146489) (788594021093769034286366307951656434730176527681107288735025764248139001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (788594021093769034286366307951656434730176527681107288735025764248139001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (788594021093769034286366307951656434730176527681107288735025764248139001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7004132075505988432196879655829085428855415773581529114617995146489 : Int) * 788594021093769034286366307951656434730176527681107288735025764248139001 = (7004132075505988432196879655829085428855415773581529114617995146489 : Int) * 788594021093769034286366307951656434730176527681107288735025764248139001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP2 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 2 q11EdgeS002G028082E2LogP2 q11EdgeS002G028082E2LogP3 q11EdgeS002G028082E2LogP2_exact hBridge19
theorem q11EdgeS002G028082E2LogP4_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082E2LogP4 := by
  have hBridge1 : q11EdgeS002G028082E2LogP4 = N3.frac (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481) (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP3 = N3.frac (7004132075505988432196879655829085428855415773581529114617995146489) (788594021093769034286366307951656434730176527681107288735025764248139001) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (788594021093769034286366307951656434730176527681107288735025764248139001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7004132075505988432196879655829085428855415773581529114617995146489 : Int) * (19133075075955467962729 : Int) * (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 : Int) = (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481 : Int) * 788594021093769034286366307951656434730176527681107288735025764248139001 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP3 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481) (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481 : Int) * 728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 = (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481 : Int) * 728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP3 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 3 q11EdgeS002G028082E2LogP3 q11EdgeS002G028082E2LogP4 q11EdgeS002G028082E2LogP3_exact hBridge19
theorem q11EdgeS002G028082E2LogP5_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082E2LogP5 := by
  have hBridge1 : q11EdgeS002G028082E2LogP5 = N3.frac (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649) (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP4 = N3.frac (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481) (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (134010584842563869090172994804868646233465044260406381562766576246688314617373254747208481 : Int) * (19133075075955467962729 : Int) * (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 : Int) = (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649 : Int) * 728570037248862572022356996006306247072008797969281560703484323955110457379333031973437068852001 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP4 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649) (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649 : Int) * 673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 = (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649 : Int) * 673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP4 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 4 q11EdgeS002G028082E2LogP4 q11EdgeS002G028082E2LogP5 q11EdgeS002G028082E2LogP4_exact hBridge19
theorem q11EdgeS002G028082E2LogP6_exact : (q11EdgeS002G028082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082E2LogP6 := by
  have hBridge1 : q11EdgeS002G028082E2LogP6 = N3.frac (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121) (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001) := rfl
  have hBridge2 : q11EdgeS002G028082E2LogP5 = N3.frac (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649) (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001) := rfl
  have hBridge3 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hInt4 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge8 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge10 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge9.trans hBridge8
  have hInt11 : (673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2564034580765474383268398161543788230038883215529690213591435027978006451546820109675952228512398290240900704649 : Int) * (19133075075955467962729 : Int) * (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 : Int) = (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121 : Int) * 673114790346212467441198005987435563215646997856787750855979024829337242181886797285556222963455677324939556647258565001 * 923884809877642713713001 := rfl
  have hBridge15 : (q11EdgeS002G028082E2LogP5 * (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121) (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121 : Int) * 621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 = (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121 : Int) * 621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 := rfl
  have hBridge19 : (q11EdgeS002G028082E2LogP5 * (q11EdgeS002G028082E2LogY ^ 2)) = q11EdgeS002G028082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2LogY ^ 2) 5 q11EdgeS002G028082E2LogP5 q11EdgeS002G028082E2LogP6 q11EdgeS002G028082E2LogP5_exact hBridge19
def q11EdgeS002G028082E2LogPositive : QI := ⟨((-1842914829427 : Rat) / 1099511627776), ((-921457414687 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082E2LogPositive_exact : logPos q11EdgeS002G028082E2LogArgument q11EdgeS002G028082E2LogK = q11EdgeS002G028082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082E2LogArgument q11EdgeS002G028082E2LogK q11EdgeS002G028082E2LogDown q11EdgeS002G028082E2LogUp q11EdgeS002G028082E2LogY q11EdgeS002G028082E2LogH0 q11EdgeS002G028082E2LogP6 q11EdgeS002G028082E2LogPositive
    q11EdgeS002G028082E2LogDown_exact q11EdgeS002G028082E2LogUp_exact q11EdgeS002G028082E2LogY_exact q11EdgeS002G028082E2LogH0_exact q11EdgeS002G028082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2LogDown = N3.frac (411433454611) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082E2LogUp = N3.frac (822866909223) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082E2LogY = N3.frac (-138322359277) (961189268499) := rfl
  have hBridge7 : q11EdgeS002G028082E2LogH0 = N3.frac (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972) (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385) := rfl
  have hBridge8 : q11EdgeS002G028082E2LogP6 = N3.frac (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121) (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (411433454611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411433454610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (961189268499 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961189268498 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-138322359277 : Int) * 1 < (0 : Int) * 961189268499 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138322359276 rfl
  have hBridge16 : q11EdgeS002G028082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082E2LogY) = N3.frac (138322359277) (961189268499) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-138322359277) (961189268499))
  have hInt18 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-138322359277 : Int) * (260960696272719451840892155748147198316737159933920481518389124072036847318077334063254731034979319481494263846898129668972 : Int) * (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) = (-36096699187011174791362383807606257492648687078756358423735458902181610023913486899167871150190411483584214916645275214090878063253244 : Int) * 961189268499 * 259149194283291799964861232305162691838024094174863284079551924559294838240026416954939145840930435770101729309194547525385 := rfl
  have hBridge22 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0) = N3.frac (-36096699187011174791362383807606257492648687078756358423735458902181610023913486899167871150190411483584214916645275214090878063253244) (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-36096699187011174791362383807606257492648687078756358423735458902181610023913486899167871150190411483584214916645275214090878063253244 : Int) * (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) = (-72193398374022349582724767615212514985297374157512716847470917804363220047826973798335742300380822967168429833290550428181756126506488 : Int) * 1 * 249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) = N3.frac (-72193398374022349582724767615212514985297374157512716847470917804363220047826973798335742300380822967168429833290550428181756126506488) (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (597744891825241354161192051803171580568306793381892451598729806883478760034106194467799144548222871514432959160270444304495876420006712171147660950514990499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138322359277 : Int) * (49057866131131825240314279318131972221052775105567229294534217490280620178825373976427986571191602471620661678364014762575960569027121 : Int) * (597744891825241354161192051803171580568306793381892451598729806883478760034106194467799144548222871514432959160270444304495876420006712171147660950514990499 : Int) = (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 961189268499 * 621880530104839840595137576324039783164340263506652739810771680107755522360177026872579280752857730012396426261476556144839389638016491817278001 := rfl
  have hBridge32 : ((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) = N3.frac (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517) (597744891825241354161192051803171580568306793381892451598729806883478760034106194467799144548222871514432959160270444304495876420006712171147660950514990499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (961189268499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-138322359277 : Int) * (-138322359277 : Int) * (923884809877642713713001 : Int) = (19133075075955467962729 : Int) * 961189268499 * 961189268499 := rfl
  have hBridge37 : (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) = N3.frac (19133075075955467962729) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082E2LogY ^ 2) = (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogY) := pow_two q11EdgeS002G028082E2LogY
  have hBridge39 : (q11EdgeS002G028082E2LogY ^ 2) = N3.frac (19133075075955467962729) (923884809877642713713001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 923884809877642713713001 - (19133075075955467962729 : Int) * 1) * (923884809877642713713001 : Int) = (904751734801687245750272 : Int) * 1 * 923884809877642713713001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2)) = N3.frac (904751734801687245750272) (923884809877642713713001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (597744891825241354161192051803171580568306793381892451598729806883478760034106194467799144548222871514432959160270444304495876420006712171147660950514990499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (923884809877642713713001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (585365969940947278591202273168218318303333012494168961042285139442222283608239512638515387757102450429990888090636255464760123498878268420931593001110601728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (904751734801687245750272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 923884809877642713713001 * (585365969940947278591202273168218318303333012494168961042285139442222283608239512638515387757102450429990888090636255464760123498878268420931593001110601728 : Int) = (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 597744891825241354161192051803171580568306793381892451598729806883478760034106194467799144548222871514432959160270444304495876420006712171147660950514990499 * (904751734801687245750272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))) = N3.frac (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517) (585365969940947278591202273168218318303333012494168961042285139442222283608239512638515387757102450429990888090636255464760123498878268420931593001110601728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (585365969940947278591202273168218318303333012494168961042285139442222283608239512638515387757102450429990888090636255464760123498878268420931593001110601728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * (292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 : Int) = (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 1 * 585365969940947278591202273168218318303333012494168961042285139442222283608239512638515387757102450429990888090636255464760123498878268420931593001110601728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2)))) = N3.frac (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517) (292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G028082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G028082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G028082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G028082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((822866909223 : Int) * 549755813888 - (411433454611 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (822866909222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (411433454611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (822866909222 : Int) = (1 : Int) * 1099511627776 * (411433454611 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) / q11EdgeS002G028082E2LogDown) = N3.frac (1) (822866909222) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-72193398374022349582724767615212514985297374157512716847470917804363220047826973798335742300380822967168429833290550428181756126506488 : Int) * 292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 - (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115) * (112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640 : Int) = (-32658551212675546938749329902776009774312753703664208130172070440886321749804409871173058782921825141402907239557807228516380814920727420367372779833714216413 : Int) * 249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 * 292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) = N3.frac (-32658551212675546938749329902776009774312753703664208130172070440886321749804409871173058782921825141402907239557807228516380814920727420367372779833714216413) (112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32658551212675546938749329902776009774312753703664208130172070440886321749804409871173058782921825141402907239557807228516380814920727420367372779833714216413 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640) * (10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000 : Int) = (-18012074308575924696853029358999125346706532987246796270092832800870800115198880379714965386334746556830734616567777707539799704605671081748420265913681201895395828700702029 : Int) * 112682949213632351128806437584882026273391604905127525000639889342627789594586106182914212143242221707773245957447479176966323773534066671029331652713790832640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogK : Rat) * L2.hi)) = N3.frac (-18012074308575924696853029358999125346706532987246796270092832800870800115198880379714965386334746556830734616567777707539799704605671081748420265913681201895395828700702029) (10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-72193398374022349582724767615212514985297374157512716847470917804363220047826973798335742300380822967168429833290550428181756126506488 : Int) * 292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 + (6785799784353386325539528608235981242061045621330151893356001284060653199925859367011358087618096175084874361131133067577163871832354789318951517 : Int) * 249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115) * (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) = (-10886183735816827034932407477370190915323682715759067667249284494334066920359235635743382356774359804645657728247484656815136117628770413018819864019373849441 : Int) * 249091424485262477785990001783443035308976136873473927017757346890836238519197524295353928635903803771409384929519615730804098783347115 * 292682984970473639295601136584109159151666506247084480521142569721111141804119756319257693878551225214995444045318127732380061749439134210465796500555300864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) = N3.frac (-10886183735816827034932407477370190915323682715759067667249284494334066920359235635743382356774359804645657728247484656815136117628770413018819864019373849441) (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (822866909222 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10886183735816827034932407477370190915323682715759067667249284494334066920359235635743382356774359804645657728247484656815136117628770413018819864019373849441 : Int) * 822866909222 + (1 : Int) * 37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880) * (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) = (-10886183735771180548665601889058009430752253616626010568023002245525535352736414561544700379813817487067574539827209253376212938341120674605711416090159938401 : Int) * 37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 * 822866909222 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) / q11EdgeS002G028082E2LogDown)) = N3.frac (-10886183735771180548665601889058009430752253616626010568023002245525535352736414561544700379813817487067574539827209253376212938341120674605711416090159938401) (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10886183735771180548665601889058009430752253616626010568023002245525535352736414561544700379813817487067574539827209253376212938341120674605711416090159938401 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880) * (3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000 : Int) = (-6004024769354854674539430332100849864043168691234494081447562394330947566806518744315331211940253167571621951060583650678292645096896529110277306505735373974946565674185617 : Int) * 37560983071210783709602145861627342091130534968375841666879963114209263198195368727638070714414073902591081985815826392322107924511355557009777217571263610880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) / q11EdgeS002G028082E2LogDown)) + ((q11EdgeS002G028082E2LogK : Rat) * L2.lo)) = N3.frac (-6004024769354854674539430332100849864043168691234494081447562394330947566806518744315331211940253167571621951060583650678292645096896529110277306505735373974946565674185617) (3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1842914829427 : Int) * 10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000 ≤ (-18012074308575924696853029358999125346706532987246796270092832800870800115198880379714965386334746556830734616567777707539799704605671081748420265913681201895395828700702029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403464346122015535195365903193607973753593227109984185881232342861454743370391690232826738853571003927994094723964966881813733125911251569639955453363905450652980264042496 rfl
  have hInt115 : (-18012074308575924696853029358999125346706532987246796270092832800870800115198880379714965386334746556830734616567777707539799704605671081748420265913681201895395828700702029 : Int) * 1099511627776 < ((-1842914829427 : Int)+1) * 10746283456195101845627444990623667361582909098160507679046620306265620192965136163989468778919431849267315479035137098023064019540220896819050946494464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7342819110073086310432079087430059387829315871050523493165387963404165449594744473756642040065860845339321384311172131141250286414309645249410991041100094549347019735957503 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogK : Rat) * L2.hi))) = N3.frac (-1842914829427) 1099511627776 := root129_rdn_cert (-1842914829427 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1842914829374 : Int)-1) * 3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000 < (-6004024769354854674539430332100849864043168691234494081447562394330947566806518744315331211940253167571621951060583650678292645096896529110277306505735373974946565674185617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2281243610978377360184437029015083085337581485612590885827740150357565717425923860058173587257659794996685527733779742911918702478014815885149928262394132955285389163102207 rfl
  have hInt119 : (-6004024769354854674539430332100849864043168691234494081447562394330947566806518744315331211940253167571621951060583650678292645096896529110277306505735373974946565674185617 : Int) * 1099511627776 ≤ (-1842914829374 : Int) * 3582094485398367281875814996874555787194303032720169226348873435421873397655045387996489592973143949755771826345045699341021339846740298939683648831488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1300850874419989921691377967859472701856721547107578340521133285064307680229121527938316005715484154759086298611265956429102637368725483054533720569093867044714610836897792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) / q11EdgeS002G028082E2LogDown)) + ((q11EdgeS002G028082E2LogK : Rat) * L2.lo))) = N3.frac (-1842914829374) 1099511627776 := root129_rup_cert (-1842914829374 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082E2LogPositive.lo = N3.frac (-1842914829427) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G028082E2LogPositive.hi = N3.frac (-921457414687) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1842914829427 : Int) * 1099511627776 = (-1842914829427 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogK : Rat) * L2.hi))) = q11EdgeS002G028082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1842914829374 : Int) * 549755813888 = (-921457414687 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082E2LogY * q11EdgeS002G028082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082E2LogY) * q11EdgeS002G028082E2LogP6) / ((1 : Rat) - (q11EdgeS002G028082E2LogY ^ 2))))) + ((q11EdgeS002G028082E2LogUp - q11EdgeS002G028082E2LogDown) / q11EdgeS002G028082E2LogDown)) + ((q11EdgeS002G028082E2LogK : Rat) * L2.lo))) = q11EdgeS002G028082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082E2LogValue : QI := ⟨((-1842914829427 : Rat) / 1099511627776), ((-921457414687 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082E2LogValue_exact : logI q11EdgeS002G028082E2LogArgument = q11EdgeS002G028082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082E2LogArgument q11EdgeS002G028082E2LogK q11EdgeS002G028082E2LogPositive q11EdgeS002G028082E2LogValue q11EdgeS002G028082E2LogK_exact q11EdgeS002G028082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2LogArgument = N3.frac (1157902644637849545761799437573168089361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (1157902644637849545761799437573168089361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157902644637849545761799437573168089360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082E2LogPositive.lo = N3.frac (-1842914829427) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G028082E2LogPositive.hi = N3.frac (-921457414687) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082E2LogValue.lo = N3.frac (-1842914829427) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G028082E2LogValue.hi = N3.frac (-921457414687) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1842914829427 : Int) * 1099511627776 = (-1842914829427 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G028082E2LogPositive.lo = q11EdgeS002G028082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-921457414687 : Int) * 549755813888 = (-921457414687 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082E2LogPositive.hi = q11EdgeS002G028082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082E2AtanMagnitude : Rat := ((30581263672311109481 : Rat) / 14922766393750000000)
def q11EdgeS002G028082E2AtanReduced : Rat := ((14922766393750000000 : Rat) / 30581263672311109481)
def q11EdgeS002G028082E2AtanRatio : Rat := ((-735730884811109481 : Rat) / 76085293738372218962)
def q11EdgeS002G028082E2AtanDown : Rat := ((-5316038245 : Rat) / 549755813888)
def q11EdgeS002G028082E2AtanUp : Rat := ((-10632076489 : Rat) / 1099511627776)
def q11EdgeS002G028082E2AtanIndex : Nat := 2
theorem q11EdgeS002G028082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082E2AtanArgument = q11EdgeS002G028082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082E2AtanArgument = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (30581263672311109481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30581263672311109481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082E2AtanMagnitude = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30581263672311109481 : Int) * 14922766393750000000 = (30581263672311109481 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082E2AtanArgument = q11EdgeS002G028082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082E2AtanMagnitude = q11EdgeS002G028082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G028082E2AtanMagnitude = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (30581263672311109481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15658497278561109480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (30581263672311109481 : Int) = (14922766393750000000 : Int) * 1 * (30581263672311109481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082E2AtanMagnitude) = N3.frac (14922766393750000000) (30581263672311109481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082E2AtanReduced = N3.frac (14922766393750000000) (30581263672311109481) := rfl
  have hInt14 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 30581263672311109481 = (14922766393750000000 : Int) * 30581263672311109481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082E2AtanMagnitude) = q11EdgeS002G028082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082E2AtanIndex_exact : atIdx q11EdgeS002G028082E2AtanReduced = q11EdgeS002G028082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G028082E2AtanReduced = N3.frac (14922766393750000000) (30581263672311109481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30581263672311109481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30581263672311109480 rfl
  have hInt12 : (1 : Int) * 30581263672311109481 ≤ (14922766393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88800867477688890519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30581263672311109481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30581263672311109480 rfl
  have hInt24 : (3 : Int) * 30581263672311109481 ≤ (14922766393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27638340133066671557 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30581263672311109481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30581263672311109480 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (14922766393750000000 : Int) * 8 < (5 : Int) * 30581263672311109481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33524187211555547404 rfl
  have hBridge37 : q11EdgeS002G028082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G028082E2AtanIndex]
theorem q11EdgeS002G028082E2AtanRatio_exact : (q11EdgeS002G028082E2AtanReduced - (q11EdgeS002G028082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082E2AtanReduced * ((q11EdgeS002G028082E2AtanIndex : Rat) / 4)) = q11EdgeS002G028082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G028082E2AtanReduced = N3.frac (14922766393750000000) (30581263672311109481) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G028082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G028082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G028082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61162527344622218962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 2 - (1 : Int) * 30581263672311109481) * (61162527344622218962 : Int) = (-735730884811109481 : Int) * 30581263672311109481 * 2 := rfl
  have hBridge16 : (q11EdgeS002G028082E2AtanReduced - ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-735730884811109481) (61162527344622218962) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (1 : Int) * (30581263672311109481 : Int) = (7461383196875000000 : Int) * 30581263672311109481 * 2 := rfl
  have hBridge22 : (q11EdgeS002G028082E2AtanReduced * ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (7461383196875000000) (30581263672311109481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30581263672311109481 + (7461383196875000000 : Int) * 1) * (30581263672311109481 : Int) = (38042646869186109481 : Int) * 1 * 30581263672311109481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082E2AtanReduced * ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (38042646869186109481) (30581263672311109481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61162527344622218962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30581263672311109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76085293738372218962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38042646869186109481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-735730884811109481 : Int) * 30581263672311109481 * (76085293738372218962 : Int) = (-735730884811109481 : Int) * 61162527344622218962 * (38042646869186109481 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082E2AtanReduced - ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082E2AtanReduced * ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-735730884811109481) (76085293738372218962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082E2AtanRatio = N3.frac (-735730884811109481) (76085293738372218962) := rfl
  have hInt35 : (76085293738372218962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76085293738372218962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-735730884811109481 : Int) * 76085293738372218962 = (-735730884811109481 : Int) * 76085293738372218962 := rfl
  have hBridge38 : ((q11EdgeS002G028082E2AtanReduced - ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082E2AtanReduced * ((q11EdgeS002G028082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082E2AtanDown_exact : rdn q11EdgeS002G028082E2AtanRatio = q11EdgeS002G028082E2AtanDown := by
  have hBridge1 : q11EdgeS002G028082E2AtanRatio = N3.frac (-735730884811109481) (76085293738372218962) := rfl
  have hInt2 : 0 < (76085293738372218962 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-10632076490 : Int) * 76085293738372218962 ≤ (-735730884811109481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26751740352155859124 rfl
  have hInt4 : (-735730884811109481 : Int) * 1099511627776 < ((-10632076490 : Int)+1) * 76085293738372218962 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49333553386216359837 rfl
  have hBridge5 : (rdn q11EdgeS002G028082E2AtanRatio) = N3.frac (-10632076490) 1099511627776 := root129_rdn_cert (-10632076490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10632076490 : Int) * 549755813888 = (-5316038245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082E2AtanRatio) = q11EdgeS002G028082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082E2AtanUp_exact : rup q11EdgeS002G028082E2AtanRatio = q11EdgeS002G028082E2AtanUp := by
  have hBridge1 : q11EdgeS002G028082E2AtanRatio = N3.frac (-735730884811109481) (76085293738372218962) := rfl
  have hInt2 : 0 < (76085293738372218962 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-10632076489 : Int)-1) * 76085293738372218962 < (-735730884811109481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26751740352155859123 rfl
  have hInt4 : (-735730884811109481 : Int) * 1099511627776 ≤ (-10632076489 : Int) * 76085293738372218962 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49333553386216359838 rfl
  have hBridge5 : (rup q11EdgeS002G028082E2AtanRatio) = N3.frac (-10632076489) 1099511627776 := root129_rup_cert (-10632076489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082E2AtanUp = N3.frac (-10632076489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-10632076489 : Int) * 1099511627776 = (-10632076489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082E2AtanRatio) = q11EdgeS002G028082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082E2AtanH0 : Rat := ((249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351 : Rat) / (99 * 2 ^ 390))
def q11EdgeS002G028082E2AtanH1 : Rat := ((275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713 : Rat) / (99 * 2 ^ 312))
def q11EdgeS002G028082E2AtanH2 : Rat := ((2732909024657714632968370964511477815026300467868931376898440634149474091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G028082E2AtanH3 : Rat := ((9042383763497236800933533539461681514981377461839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G028082E2AtanH4 : Rat := ((3324291661576629506321759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082E2AtanP1 : Rat := ((28260262622302680025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082E2AtanP2 : Rat := ((798642443481517948877958666297534000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082E2AtanP3 : Rat := ((22569845194105222353256929076633500499700716387497525015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082E2AtanP4 : Rat := ((637829752530129591312343571301405053889049132359306099645262814027917500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082E2AtanP5 : Rat := ((18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082E2AtanP6 : Rat := ((509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082E2AtanH6_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 6 0 = q11EdgeS002G028082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082E2AtanH5_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 5 1 = q11EdgeS002G028082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-28260262622302680025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH6)) = q11EdgeS002G028082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 5 0 q11EdgeS002G028082E2AtanH6 q11EdgeS002G028082E2AtanH5 q11EdgeS002G028082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a1456663a9495c9 : q11EdgeS002G028082E2AtanH4 = N3.frac (3324291661576629506321759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanH4_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 4 2 = q11EdgeS002G028082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH4 = N3.frac (3324291661576629506321759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a1456663a9495c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-28260262622302680025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-28260262622302680025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH5) = N3.frac (-28260262622302680025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-28260262622302680025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324291661576629506321759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH5)) = N3.frac (3324291661576629506321759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324291661576629506321759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324291661576629506321759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH5)) = q11EdgeS002G028082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 4 1 q11EdgeS002G028082E2AtanH5 q11EdgeS002G028082E2AtanH4 q11EdgeS002G028082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2b7848a68de3d64c : q11EdgeS002G028082E2AtanH3 = N3.frac (9042383763497236800933533539461681514981377461839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanH3_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 3 3 = q11EdgeS002G028082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH3 = N3.frac (9042383763497236800933533539461681514981377461839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b7848a68de3d64c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH4 = N3.frac (3324291661576629506321759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6a1456663a9495c9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-28260262622302680025 : Int) * (3324291661576629506321759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-93945355389286493109480424331381305672163975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH4) = N3.frac (-93945355389286493109480424331381305672163975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-93945355389286493109480424331381305672163975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042383763497236800933533539461681514981377461839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH4)) = N3.frac (9042383763497236800933533539461681514981377461839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042383763497236800933533539461681514981377461839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042383763497236800933533539461681514981377461839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH4)) = q11EdgeS002G028082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 3 2 q11EdgeS002G028082E2AtanH4 q11EdgeS002G028082E2AtanH3 q11EdgeS002G028082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bca73477e44f54a : q11EdgeS002G028082E2AtanH2 = N3.frac (2732909024657714632968370964511477815026300467868931376898440634149474091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanH2_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 2 4 = q11EdgeS002G028082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH2 = N3.frac (2732909024657714632968370964511477815026300467868931376898440634149474091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bca73477e44f54a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH3 = N3.frac (9042383763497236800933533539461681514981377461839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2b7848a68de3d64c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-28260262622302680025 : Int) * (9042383763497236800933533539461681514981377461839 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-36505734269725371158471390044852828867737022108339789183791695009425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH3) = N3.frac (-36505734269725371158471390044852828867737022108339789183791695009425) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-36505734269725371158471390044852828867737022108339789183791695009425 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732909024657714632968370964511477815026300467868931376898440634149474091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH3)) = N3.frac (2732909024657714632968370964511477815026300467868931376898440634149474091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732909024657714632968370964511477815026300467868931376898440634149474091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732909024657714632968370964511477815026300467868931376898440634149474091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH3)) = q11EdgeS002G028082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 2 3 q11EdgeS002G028082E2AtanH3 q11EdgeS002G028082E2AtanH2 q11EdgeS002G028082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5beaa933db2115cd : q11EdgeS002G028082E2AtanH1 = N3.frac (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanH1_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 1 5 = q11EdgeS002G028082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH1 = N3.frac (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5beaa933db2115cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH2 = N3.frac (2732909024657714632968370964511477815026300467868931376898440634149474091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8bca73477e44f54a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-28260262622302680025 : Int) * (2732909024657714632968370964511477815026300467868931376898440634149474091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-15446545351937617231584925111632707466743519455379315877383615197844652769690021054720146455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH2) = N3.frac (-15446545351937617231584925111632707466743519455379315877383615197844652769690021054720146455) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-15446545351937617231584925111632707466743519455379315877383615197844652769690021054720146455 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH2)) = N3.frac (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH2)) = q11EdgeS002G028082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 1 4 q11EdgeS002G028082E2AtanH2 q11EdgeS002G028082E2AtanH1 q11EdgeS002G028082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_66e0e4c13cf0159e : q11EdgeS002G028082E2AtanH0 = N3.frac (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanH0_exact : hsum (-q11EdgeS002G028082E2AtanDown ^ 2) 0 6 = q11EdgeS002G028082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge8 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (-28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082E2AtanH0 = N3.frac (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66e0e4c13cf0159e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082E2AtanH1 = N3.frac (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5beaa933db2115cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-28260262622302680025 : Int) * (275326632303827877691501681885807194565538136315581891810108448643135166873641005880342736372713 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-7780802935820340591395621057262972204239897091831056680539709447858630293780904883914424868763868341087347180157825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH1) = N3.frac (-7780802935820340591395621057262972204239897091831056680539709447858630293780904883914424868763868341087347180157825) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-7780802935820340591395621057262972204239897091831056680539709447858630293780904883914424868763868341087347180157825 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH1)) = N3.frac (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082E2AtanDown ^ 2)) * q11EdgeS002G028082E2AtanH1)) = q11EdgeS002G028082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082E2AtanDown ^ 2) 0 5 q11EdgeS002G028082E2AtanH1 q11EdgeS002G028082E2AtanH0 q11EdgeS002G028082E2AtanH1_exact hBridge33
theorem q11EdgeS002G028082E2AtanP0_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bf3062d590b9849 : q11EdgeS002G028082E2AtanP1 = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP1_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP1 = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bf3062d590b9849
  have hBridge2 : q11EdgeS002G028082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP0 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28260262622302680025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (28260262622302680025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP0 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 0 q11EdgeS002G028082E2AtanP0 q11EdgeS002G028082E2AtanP1 q11EdgeS002G028082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_12d02f2c6e28fe46 : q11EdgeS002G028082E2AtanP2 = N3.frac (798642443481517948877958666297534000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP2_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP2 = N3.frac (798642443481517948877958666297534000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12d02f2c6e28fe46
  have hBridge2 : q11EdgeS002G028082E2AtanP1 = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9bf3062d590b9849
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28260262622302680025 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (798642443481517948877958666297534000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP1 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (798642443481517948877958666297534000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (798642443481517948877958666297534000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (798642443481517948877958666297534000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP1 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 1 q11EdgeS002G028082E2AtanP1 q11EdgeS002G028082E2AtanP2 q11EdgeS002G028082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f7bcc77f38907db2 : q11EdgeS002G028082E2AtanP3 = N3.frac (22569845194105222353256929076633500499700716387497525015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP3_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP3 = N3.frac (22569845194105222353256929076633500499700716387497525015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7bcc77f38907db2
  have hBridge2 : q11EdgeS002G028082E2AtanP2 = N3.frac (798642443481517948877958666297534000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12d02f2c6e28fe46
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (798642443481517948877958666297534000625 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22569845194105222353256929076633500499700716387497525015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP2 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (22569845194105222353256929076633500499700716387497525015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22569845194105222353256929076633500499700716387497525015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22569845194105222353256929076633500499700716387497525015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP2 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 2 q11EdgeS002G028082E2AtanP2 q11EdgeS002G028082E2AtanP3 q11EdgeS002G028082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_224f5c53f5a21228 : q11EdgeS002G028082E2AtanP4 = N3.frac (637829752530129591312343571301405053889049132359306099645262814027917500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP4_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP4 = N3.frac (637829752530129591312343571301405053889049132359306099645262814027917500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_224f5c53f5a21228
  have hBridge2 : q11EdgeS002G028082E2AtanP3 = N3.frac (22569845194105222353256929076633500499700716387497525015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f7bcc77f38907db2
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22569845194105222353256929076633500499700716387497525015625 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (637829752530129591312343571301405053889049132359306099645262814027917500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP3 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (637829752530129591312343571301405053889049132359306099645262814027917500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637829752530129591312343571301405053889049132359306099645262814027917500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (637829752530129591312343571301405053889049132359306099645262814027917500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP3 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 3 q11EdgeS002G028082E2AtanP3 q11EdgeS002G028082E2AtanP4 q11EdgeS002G028082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2440c6ff974913e2 : q11EdgeS002G028082E2AtanP5 = N3.frac (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP5_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP5 = N3.frac (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2440c6ff974913e2
  have hBridge2 : q11EdgeS002G028082E2AtanP4 = N3.frac (637829752530129591312343571301405053889049132359306099645262814027917500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_224f5c53f5a21228
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637829752530129591312343571301405053889049132359306099645262814027917500390625 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP4 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP4 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 4 q11EdgeS002G028082E2AtanP4 q11EdgeS002G028082E2AtanP5 q11EdgeS002G028082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c8c8d46e9eb7c577 : q11EdgeS002G028082E2AtanP6 = N3.frac (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanP6_exact : (q11EdgeS002G028082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G028082E2AtanP6 = N3.frac (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8c8d46e9eb7c577
  have hBridge2 : q11EdgeS002G028082E2AtanP5 = N3.frac (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2440c6ff974913e2
  have hBridge3 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5316038245 : Int) * (-5316038245 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (28260262622302680025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082E2AtanDown ^ 2) = (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanDown) := pow_two q11EdgeS002G028082E2AtanDown
  have hBridge10 : (q11EdgeS002G028082E2AtanDown ^ 2) = N3.frac (28260262622302680025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18025236314819789543621922393222749075472689494581492580270371241862974840470390506434921884765625 : Int) * (28260262622302680025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082E2AtanP5 * (q11EdgeS002G028082E2AtanDown ^ 2)) = N3.frac (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082E2AtanP5 * (q11EdgeS002G028082E2AtanDown ^ 2)) = q11EdgeS002G028082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082E2AtanDown ^ 2) 5 q11EdgeS002G028082E2AtanP5 q11EdgeS002G028082E2AtanP6 q11EdgeS002G028082E2AtanP5_exact hBridge19
def q11EdgeS002G028082E2AtanSeries : QI := ⟨((-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015 : Rat) / (1287 * 2 ^ 507)), ((-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS002G028082E2AtanShifted : QI := ⟨((116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477 : Rat) / (613689422607421875 * 2 ^ 507)), ((23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS002G028082E2AtanPositive : QI := ⟨((57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Rat) / (122737884521484375 * 2 ^ 507)), ((287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS002G028082E2AtanValue : QI := ⟨((613977317007 : Rat) / 549755813888), ((38373582313 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_a4041ffd2a8ed925 : q11EdgeS002G028082E2AtanSeries.lo = N3.frac (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66310d6bde042a1c : q11EdgeS002G028082E2AtanSeries.hi = N3.frac (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanSeries_exact : atser q11EdgeS002G028082E2AtanRatio = q11EdgeS002G028082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082E2AtanRatio q11EdgeS002G028082E2AtanDown q11EdgeS002G028082E2AtanUp q11EdgeS002G028082E2AtanH0 q11EdgeS002G028082E2AtanP6 q11EdgeS002G028082E2AtanSeries
    q11EdgeS002G028082E2AtanDown_exact q11EdgeS002G028082E2AtanUp_exact q11EdgeS002G028082E2AtanH0_exact q11EdgeS002G028082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2AtanDown = N3.frac (-5316038245) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082E2AtanUp = N3.frac (-10632076489) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082E2AtanH0 = N3.frac (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_66e0e4c13cf0159e
  have hBridge7 : q11EdgeS002G028082E2AtanP6 = N3.frac (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c8c8d46e9eb7c577
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5316038245 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5316038244 rfl
  have hBridge11 : q11EdgeS002G028082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-5316038245 : Int) * (249643330457419599948408602453452674096780988120577239031439847299853034513912545529036876566082061631809707599403828351 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (-1327113492320815937338340157529555247796008564237879274167640985662978714355264076617663793840636509443147514160697890713331283995 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) = N3.frac (-1327113492320815937338340157529555247796008564237879274167640985662978714355264076617663793840636509443147514160697890713331283995) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G028082E2AtanDown) = N3.frac (5316038245) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5316038245) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5316038245 : Int) * (509397912085874602083925613678535863878194625426266226842222270599217500004118155998034422225779268234922656494140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) = N3.frac (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat)) = N3.frac (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-1327113492320815937338340157529555247796008564237879274167640985662978714355264076617663793840636509443147514160697890713331283995 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) - (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat))) = N3.frac (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-1327113492320815937338340157529555247796008564237879274167640985662978714355264076617663793840636509443147514160697890713331283995 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2707978782571657108952305262050191787980596650319480689445099171296179297095179774784427133378720614864962486539849180908203125 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-5214240740883119687045133741204315883998038803969135202912951406436361359422671050885334950437198914431221080764548553632883664791160707509578124631363265 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) + (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat))) = N3.frac (-5214240740883119687045133741204315883998038803969135202912951406436361359422671050885334950437198914431221080764548553632883664791160707509578124631363265) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10632076489 : Int) * 549755813888 - (-5316038245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G028082E2AtanUp - q11EdgeS002G028082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-5214240740883119687045133741204315883998038803969135202912951406436361359422671050885334950437198914431221080764548553632883664791160707509578124631363265 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) + (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G028082E2AtanUp - q11EdgeS002G028082E2AtanDown)) = N3.frac (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G028082E2AtanSeries.lo = N3.frac (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4041ffd2a8ed925
  have hBridge53 : q11EdgeS002G028082E2AtanSeries.hi = N3.frac (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66310d6bde042a1c
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) - (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat))) = q11EdgeS002G028082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G028082E2AtanDown * q11EdgeS002G028082E2AtanH0) + (((-q11EdgeS002G028082E2AtanDown) * q11EdgeS002G028082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G028082E2AtanUp - q11EdgeS002G028082E2AtanDown)) = q11EdgeS002G028082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ede53f80e7de3301 : q11EdgeS002G028082E2AtanShifted.lo = N3.frac (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fab25f83311a60c6 : q11EdgeS002G028082E2AtanShifted.hi = N3.frac (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanShifted_exact : atanS q11EdgeS002G028082E2AtanReduced = q11EdgeS002G028082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082E2AtanReduced q11EdgeS002G028082E2AtanRatio q11EdgeS002G028082E2AtanIndex q11EdgeS002G028082E2AtanSeries q11EdgeS002G028082E2AtanShifted
    q11EdgeS002G028082E2AtanIndex_exact q11EdgeS002G028082E2AtanRatio_exact q11EdgeS002G028082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G028082E2AtanSeries.lo = N3.frac (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a4041ffd2a8ed925
  have hBridge9 : q11EdgeS002G028082E2AtanSeries.hi = N3.frac (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66310d6bde042a1c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-5214240740883119687045134277384114833186146376525577088850925426594498122679847561014970867080699739276816488081120962619565408053733042399715944455582015 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G028082E2AtanSeries.lo) = N3.frac (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (-5214240740392678966310675489032915049678726665846766329669565435836296050946370583617141792100427191452374136565000548218668537390472042385158688206900929 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G028082E2AtanSeries.hi) = N3.frac (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G028082E2AtanShifted.lo = N3.frac (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ede53f80e7de3301
  have hBridge21 : q11EdgeS002G028082E2AtanShifted.hi = N3.frac (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab25f83311a60c6
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G028082E2AtanSeries.lo) = q11EdgeS002G028082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G028082E2AtanSeries.hi) = q11EdgeS002G028082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G028082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_8cb35956f8228f82 : q11EdgeS002G028082E2AtanPositive.lo = N3.frac (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1e0f4a6d71b883ac : q11EdgeS002G028082E2AtanPositive.hi = N3.frac (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082E2AtanPositive_exact : atanP q11EdgeS002G028082E2AtanMagnitude = q11EdgeS002G028082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082E2AtanMagnitude q11EdgeS002G028082E2AtanReduced q11EdgeS002G028082E2AtanShifted q11EdgeS002G028082E2AtanPositive
    q11EdgeS002G028082E2AtanReduced_exact q11EdgeS002G028082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2AtanMagnitude = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (30581263672311109481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15658497278561109480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082E2AtanShifted.lo = N3.frac (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ede53f80e7de3301
  have hBridge24 : q11EdgeS002G028082E2AtanShifted.hi = N3.frac (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fab25f83311a60c6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) - (23346475769319438696891458481520734900473690733406727086438053845199211215408574209818827097142441281197549073806943439465726142530696398343340171395458233659433420297999 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082E2AtanShifted.hi) = N3.frac (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (116732378846363333124658048450306550302212283523631820907958873154154266644091040917462039303811803852764281960828959788407720192357528843889394266790683777840951658679477 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082E2AtanShifted.lo) = N3.frac (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082E2AtanPositive.lo = N3.frac (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cb35956f8228f82
  have hBridge46 : q11EdgeS002G028082E2AtanPositive.hi = N3.frac (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e0f4a6d71b883ac
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082E2AtanShifted.hi) = q11EdgeS002G028082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082E2AtanShifted.lo) = q11EdgeS002G028082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082E2AtanValue_exact : atanI q11EdgeS002G028082E2AtanArgument = q11EdgeS002G028082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082E2AtanArgument q11EdgeS002G028082E2AtanMagnitude q11EdgeS002G028082E2AtanPositive q11EdgeS002G028082E2AtanValue
    q11EdgeS002G028082E2AtanMagnitude_exact q11EdgeS002G028082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2AtanArgument = N3.frac (30581263672311109481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (30581263672311109481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30581263672311109481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082E2AtanPositive.lo = N3.frac (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cb35956f8228f82
  have hBridge10 : q11EdgeS002G028082E2AtanPositive.hi = N3.frac (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1e0f4a6d71b883ac
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1227954634014 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4280904918184527409591690117082411867970189792887355050633215698551363322199083805618564707593920953728141064682428172786049799847483015040191700214261936280712410824704 rfl
  have hInt13 : (57433982442387093564453995717228562173080413667862548017802258399055173390425346174558286280717098867681764632937800890927093386834998688874516176186206610591002265151729 : Int) * 1099511627776 < ((1227954634014 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 47145532000301002213296190007638292586409916570118313700160192391533160554422207113995309911832820382370383867839175970144401972302840481781510143139338063719287589175295 rfl
  have hBridge14 : (rdn q11EdgeS002G028082E2AtanPositive.lo) = N3.frac (1227954634014) 1099511627776 := root129_rdn_cert (1227954634014 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1227954634016 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21404526287241879169507065068234217396531342019231838740446625710344873372426437283574985098310107125839886839331366405658259258522984077882940053733602368251257136611327 rfl
  have hInt17 : (287169912212169328183354883466402073306130435485832572224602190726192798103848396206675640682401429164622633438380430396958840577783986695773148765421398530831769314653003 : Int) * 1099511627776 ≤ (1227954634016 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 235727658305185768944932335555369304875369189795796505013520414740077746010680017314494387998823599554652737823276654308993999602228633406225569163034397631748742863388672 rfl
  have hBridge18 : (rup q11EdgeS002G028082E2AtanPositive.hi) = N3.frac (1227954634016) 1099511627776 := root129_rup_cert (1227954634016 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082E2AtanValue.lo = N3.frac (613977317007) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G028082E2AtanValue.hi = N3.frac (38373582313) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1227954634014 : Int) * 549755813888 = (613977317007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082E2AtanPositive.lo) = q11EdgeS002G028082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1227954634016 : Int) * 34359738368 = (38373582313 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082E2AtanPositive.hi) = q11EdgeS002G028082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082E2 : EV := ⟨⟨((-276344919739 : Rat) / 549755813888), ((-276344919733 : Rat) / 549755813888)⟩, ⟨((-1842914829427 : Rat) / 2199023255552), ((-921457414687 : Rat) / 1099511627776)⟩, ⟨((613977317007 : Rat) / 549755813888), ((38373582313 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS002G028082E2AtU_exact : edge q11EdgeS002G028082E2U q11EdgeS002G028082Y = q11EdgeS002G028082E2 := by
  refine q11Edge082_exact q11EdgeS002G028082E2U q11EdgeS002G028082Y q11EdgeS002G028082E2LogArgument q11EdgeS002G028082E2AtanArgument q11EdgeS002G028082E2LogValue q11EdgeS002G028082E2AtanValue q11EdgeS002G028082E2
    q11EdgeS002G028082E2LogArgument_exact q11EdgeS002G028082E2AtanArgument_exact q11EdgeS002G028082E2LogValue_exact q11EdgeS002G028082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082E2U = N3.frac (30581263672311109481) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (30581263672311109481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30581263672311109481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082E2LogValue.lo = N3.frac (-1842914829427) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G028082E2LogValue.hi = N3.frac (-921457414687) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1842914829427 : Int) * (2199023255552 : Int) = (-1842914829427 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) = N3.frac (-1842914829427) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-921457414687 : Int) * (1099511627776 : Int) = (-921457414687 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) = N3.frac (-921457414687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082E2AtanValue.lo = N3.frac (613977317007) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G028082E2AtanValue.hi = N3.frac (38373582313) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1842914829427 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4041938084979 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4041938084979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30581263672311109481 : Int) * (-4041938084979 : Int) * (172993965937384574974102077440000 : Int) = (-123607574323899026842739950585899 : Int) * 78668547729368845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) - (1 : Rat))) = N3.frac (-123607574323899026842739950585899) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (613977317007 : Int) * (540606143554326796794068992 : Int) = (114528000909460624168828125 : Int) * 15733709545873769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.lo) = N3.frac (114528000909460624168828125) (540606143554326796794068992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (540606143554326796794068992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172993965937384574974102077440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-123607574323899026842739950585899 : Int) * 540606143554326796794068992 + (114528000909460624168828125 : Int) * 172993965937384574974102077440000) * (172993965937384574974102077440000 : Int) = (-86958614032871627108714950585899 : Int) * 172993965937384574974102077440000 * 540606143554326796794068992 := rfl
  have hBridge57 : ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.lo)) = N3.frac (-86958614032871627108714950585899) (172993965937384574974102077440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-921457414687 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2020969042463 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2020969042463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30581263672311109481 : Int) * (-2020969042463 : Int) * (86496982968692287487051038720000 : Int) = (-61803787161139109934053730891703 : Int) * 78668547729368845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) - (1 : Rat))) = N3.frac (-61803787161139109934053730891703) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33787883972145424799629312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (38373582313 : Int) * (33787883972145424799629312 : Int) = (7158000056852947421796875 : Int) * 15733709545873769 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.hi) = N3.frac (7158000056852947421796875) (33787883972145424799629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33787883972145424799629312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-61803787161139109934053730891703 : Int) * 33787883972145424799629312 + (7158000056852947421796875 : Int) * 86496982968692287487051038720000) * (86496982968692287487051038720000 : Int) = (-43479307015595564534253730891703 : Int) * 86496982968692287487051038720000 * 33787883972145424799629312 := rfl
  have hBridge77 : ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.hi)) = N3.frac (-43479307015595564534253730891703) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172993965937384574974102077440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-552689839478 : Int) * 172993965937384574974102077440000 ≤ (-86958614032871627108714950585899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168081847640869353210710773989376 rfl
  have hInt80 : (-86958614032871627108714950585899 : Int) * 1099511627776 < ((-552689839478 : Int)+1) * 172993965937384574974102077440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4912118296515221763391303450623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.lo))) = N3.frac (-552689839478) 1099511627776 := root129_rdn_cert (-552689839478 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86496982968692287487051038720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-552689839466 : Int)-1) * 86496982968692287487051038720000 < (-43479307015595564534253730891703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56437678996276469254979659497471 rfl
  have hInt84 : (-43479307015595564534253730891703 : Int) * 1099511627776 ≤ (-552689839466 : Int) * 86496982968692287487051038720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30059303972415818232071379222528 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.hi))) = N3.frac (-552689839466) 1099511627776 := root129_rup_cert (-552689839466 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082E2.g.lo = N3.frac (-276344919739) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-552689839478 : Int) * 549755813888 = (-276344919739 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.lo))) = q11EdgeS002G028082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082E2.g.hi = N3.frac (-276344919733) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-552689839466 : Int) * 549755813888 = (-276344919733 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082E2AtanValue.hi))) = q11EdgeS002G028082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082E2.l.lo = N3.frac (-1842914829427) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1842914829427 : Int) * 2199023255552 = (-1842914829427 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.lo) = q11EdgeS002G028082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082E2.l.hi = N3.frac (-921457414687) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-921457414687 : Int) * 1099511627776 = (-921457414687 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082E2LogValue.hi) = q11EdgeS002G028082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082E2.a.lo = N3.frac (613977317007) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (613977317007 : Int) * 549755813888 = (613977317007 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G028082E2AtanValue.lo = q11EdgeS002G028082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082E2.a.hi = N3.frac (38373582313) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (38373582313 : Int) * 34359738368 = (38373582313 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS002G028082E2AtanValue.hi = q11EdgeS002G028082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082E2_exact : edge (q11EdgeS002G028082X - 2) q11EdgeS002G028082Y = q11EdgeS002G028082E2 := by
  rw [q11EdgeS002G028082E2U_exact]
  exact q11EdgeS002G028082E2AtU_exact

end Li2Lean.P0.Q11Data
end
