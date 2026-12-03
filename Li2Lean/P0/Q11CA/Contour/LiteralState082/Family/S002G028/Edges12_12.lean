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
def q11EdgeS002G028082F03U : Rat := ((463258276183839756981 : Rat) / 78668547729368845000)
def q11EdgeS002G028082F03LogArgument : Rat := ((214830919409665188172390168258833138234361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082F03AtanArgument : Rat := ((463258276183839756981 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082F03U_exact : q11EdgeS002G028082X + frequencyEdge 3 = q11EdgeS002G028082F03U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 2 + (7 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (463258276183839756981 : Int) * 78668547729368845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G028082X + frequencyEdge 3) = N3.frac (463258276183839756981) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082F03U = N3.frac (463258276183839756981) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (463258276183839756981 : Int) * 78668547729368845000 = (463258276183839756981 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X + frequencyEdge 3) = q11EdgeS002G028082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082F03LogArgument_exact : q11EdgeS002G028082F03U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082F03LogArgument := by
  have hBridge1 : q11EdgeS002G028082F03U = N3.frac (463258276183839756981) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (463258276183839756981 : Int) * (463258276183839756981 : Int) * (6188740401847984058415342056634025000000 : Int) = (214608230452822753792351105758833138234361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082F03U * q11EdgeS002G028082F03U) = N3.frac (214608230452822753792351105758833138234361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03U ^ 2) = (q11EdgeS002G028082F03U * q11EdgeS002G028082F03U) := pow_two q11EdgeS002G028082F03U
  have hBridge8 : (q11EdgeS002G028082F03U ^ 2) = N3.frac (214608230452822753792351105758833138234361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214608230452822753792351105758833138234361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082F03U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082F03LogArgument = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 = (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082F03U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082F03AtanArgument_exact : q11EdgeS002G028082F03U / q11EdgeS002G028082Y = q11EdgeS002G028082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G028082F03U = N3.frac (463258276183839756981) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (463258276183839756981 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (463258276183839756981 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082F03U / q11EdgeS002G028082Y) = N3.frac (463258276183839756981) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082F03AtanArgument = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (463258276183839756981 : Int) * 14922766393750000000 = (463258276183839756981 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082F03U / q11EdgeS002G028082Y) = q11EdgeS002G028082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082F03LogK : Int := 5
def q11EdgeS002G028082F03LogDown : Rat := ((1192736115101 : Rat) / 1099511627776)
def q11EdgeS002G028082F03LogUp : Rat := ((596368057551 : Rat) / 549755813888)
def q11EdgeS002G028082F03LogY : Rat := ((93224487325 : Rat) / 2292247742877)
theorem q11EdgeS002G028082F03LogK_exact : logRed q11EdgeS002G028082F03LogArgument = q11EdgeS002G028082F03LogK := by
  have hBridge1 : q11EdgeS002G028082F03LogArgument = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1369042121883626857849378011513788920759 : Int) * 214830919409665188172390168258833138234361 + (47523818848015536049322294753978279187080 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082F03LogArgument.num = (214830919409665188172390168258833138234361 : Int) ∧ q11EdgeS002G028082F03LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (-1369042121883626857849378011513788920759) (47523818848015536049322294753978279187080) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214830919409665188172390168258833138234361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214830919409665188172390168258833138234361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214830919409665188172390168258833138234361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6188740401847984058415342056634025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6188740401847984058415342056634025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6188740401847984058415342056634025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214830919409665188172390168258833138234361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082F03LogArgument / pow2z (5 : Int)) = N3.frac (214830919409665188172390168258833138234361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (198039692859135489869290945812288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198039692859135489869290945812288799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214830919409665188172390168258833138234361 : Int) * 3 ≤ (4 : Int) * 198039692859135489869290945812288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147666013207546394959993278472655785296917 rfl
  have hBridge42 : (q11EdgeS002G028082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (198039692859135489869290945812288800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198039692859135489869290945812288799999999 rfl
  have hInt45 : (2 : Int) * 198039692859135489869290945812288800000000 ≤ (214830919409665188172390168258833138234361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248413372510724584778588613151921814703083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G028082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214830919409665188172390168258833138234361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G028082F03LogDown_exact : rdn (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK) = q11EdgeS002G028082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogArgument = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214830919409665188172390168258833138234361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK) = N3.frac (214830919409665188172390168258833138234361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198039692859135489869290945812288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192736115101 : Int) * 198039692859135489869290945812288800000000 ≤ (214830919409665188172390168258833138234361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135128610493431413224903413379516885211136 rfl
  have hInt18 : (214830919409665188172390168258833138234361 : Int) * 1099511627776 < ((1192736115101 : Int)+1) * 198039692859135489869290945812288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62911082365704076644387532432771914788863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK)) = N3.frac (1192736115101) 1099511627776 := root129_rdn_cert (1192736115101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F03LogDown = N3.frac (1192736115101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192736115101 : Int) * 1099511627776 = (1192736115101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK)) = q11EdgeS002G028082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F03LogUp_exact : rup (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK) = q11EdgeS002G028082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G028082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G028082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogArgument = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (198039692859135489869290945812288800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214830919409665188172390168258833138234361 : Int) * 1 * (198039692859135489869290945812288800000000 : Int) = (214830919409665188172390168258833138234361 : Int) * 6188740401847984058415342056634025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK) = N3.frac (214830919409665188172390168258833138234361) (198039692859135489869290945812288800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (198039692859135489869290945812288800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192736115102 : Int)-1) * 198039692859135489869290945812288800000000 < (214830919409665188172390168258833138234361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135128610493431413224903413379516885211135 rfl
  have hInt18 : (214830919409665188172390168258833138234361 : Int) * 1099511627776 ≤ (1192736115102 : Int) * 198039692859135489869290945812288800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62911082365704076644387532432771914788864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK)) = N3.frac (1192736115102) 1099511627776 := root129_rup_cert (1192736115102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082F03LogUp = N3.frac (596368057551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192736115102 : Int) * 549755813888 = (596368057551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082F03LogArgument / pow2z q11EdgeS002G028082F03LogK)) = q11EdgeS002G028082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082F03LogY_exact : logCoordinate q11EdgeS002G028082F03LogDown = q11EdgeS002G028082F03LogY := by
  have hBridge1 : q11EdgeS002G028082F03LogDown = N3.frac (1192736115101) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192736115101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (93224487325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082F03LogDown - (1 : Rat)) = N3.frac (93224487325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192736115101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2292247742877 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082F03LogDown + (1 : Rat)) = N3.frac (2292247742877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93224487325 : Int) * 1099511627776 * (2292247742877 : Int) = (93224487325 : Int) * 1099511627776 * (2292247742877 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082F03LogDown - (1 : Rat)) / (q11EdgeS002G028082F03LogDown + (1 : Rat))) = N3.frac (93224487325) (2292247742877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082F03LogDown = ((q11EdgeS002G028082F03LogDown - (1 : Rat)) / (q11EdgeS002G028082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082F03LogDown = N3.frac (93224487325) (2292247742877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt23 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93224487325 : Int) * 2292247742877 = (93224487325 : Int) * 2292247742877 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082F03LogDown = q11EdgeS002G028082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082F03LogH0 : Rat := ((308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348 : Rat) / 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973)
def q11EdgeS002G028082F03LogH1 : Rat := ((19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279 : Rat) / 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837)
def q11EdgeS002G028082F03LogH2 : Rat := ((11183390624430854331368319261975421368806485047801324713967312863552681368928 : Rat) / 55850884080117387869667158503927526756467347106685550801741210689153125610265)
def q11EdgeS002G028082F03LogH3 : Rat := ((304087097825962731503702912306014087786698933656551 : Rat) / 2125871159881624566657654200257443910642253786523357)
def q11EdgeS002G028082F03LogH4 : Rat := ((6430734900811643768612116 : Rat) / 57798396861971712146608419)
def q11EdgeS002G028082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F03LogP1 : Rat := ((8690805037009085655625 : Rat) / 5254399714724701104237129)
def q11EdgeS002G028082F03LogP2 : Rat := ((75530092191302494692340477315388136094140625 : Rat) / 27608716362099020346203301302044726112237062162641)
def q11EdgeS002G028082F03LogP3 : Rat := ((656417305661932328869833061658537446679134591054090119299072265625 : Rat) / 145067231376928280180953658451759809757058044432949482601925222569228897689)
def q11EdgeS002G028082F03LogP4 : Rat := ((5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625 : Rat) / 762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881)
def q11EdgeS002G028082F03LogP5 : Rat := ((49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625 : Rat) / 4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649)
def q11EdgeS002G028082F03LogP6 : Rat := ((430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625 : Rat) / 21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721)
theorem q11EdgeS002G028082F03LogH6_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 6 0 = q11EdgeS002G028082F03LogH6 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082F03LogH5_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 5 1 = q11EdgeS002G028082F03LogH5 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5254399714724701104237129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH6)) = q11EdgeS002G028082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 5 0 q11EdgeS002G028082F03LogH6 q11EdgeS002G028082F03LogH5 q11EdgeS002G028082F03LogH6_exact hBridge32
theorem q11EdgeS002G028082F03LogH4_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 4 2 = q11EdgeS002G028082F03LogH4 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH4 = N3.frac (6430734900811643768612116) (57798396861971712146608419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (1 : Int) * (57798396861971712146608419 : Int) = (8690805037009085655625 : Int) * 5254399714724701104237129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH5) = N3.frac (8690805037009085655625) (57798396861971712146608419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57798396861971712146608419 + (8690805037009085655625 : Int) * 9) * (57798396861971712146608419 : Int) = (6430734900811643768612116 : Int) * 9 * 57798396861971712146608419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH5)) = N3.frac (6430734900811643768612116) (57798396861971712146608419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6430734900811643768612116 : Int) * 57798396861971712146608419 = (6430734900811643768612116 : Int) * 57798396861971712146608419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH5)) = q11EdgeS002G028082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 4 1 q11EdgeS002G028082F03LogH5 q11EdgeS002G028082F03LogH4 q11EdgeS002G028082F03LogH5_exact hBridge32
theorem q11EdgeS002G028082F03LogH3_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 3 3 = q11EdgeS002G028082F03LogH3 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH3 = N3.frac (304087097825962731503702912306014087786698933656551) (2125871159881624566657654200257443910642253786523357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH4 = N3.frac (6430734900811643768612116) (57798396861971712146608419) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57798396861971712146608419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303695879983089223808236314322491987234607683789051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (6430734900811643768612116 : Int) * (303695879983089223808236314322491987234607683789051 : Int) = (55888263267643956495228283360300078870178552500 : Int) * 5254399714724701104237129 * 57798396861971712146608419 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH4) = N3.frac (55888263267643956495228283360300078870178552500) (303695879983089223808236314322491987234607683789051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303695879983089223808236314322491987234607683789051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2125871159881624566657654200257443910642253786523357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303695879983089223808236314322491987234607683789051 + (55888263267643956495228283360300078870178552500 : Int) * 7) * (2125871159881624566657654200257443910642253786523357 : Int) = (304087097825962731503702912306014087786698933656551 : Int) * 7 * 303695879983089223808236314322491987234607683789051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH4)) = N3.frac (304087097825962731503702912306014087786698933656551) (2125871159881624566657654200257443910642253786523357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2125871159881624566657654200257443910642253786523357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2125871159881624566657654200257443910642253786523357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304087097825962731503702912306014087786698933656551 : Int) * 2125871159881624566657654200257443910642253786523357 = (304087097825962731503702912306014087786698933656551 : Int) * 2125871159881624566657654200257443910642253786523357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH4)) = q11EdgeS002G028082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 3 2 q11EdgeS002G028082F03LogH4 q11EdgeS002G028082F03LogH3 q11EdgeS002G028082F03LogH4_exact hBridge32
theorem q11EdgeS002G028082F03LogH2_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 2 4 = q11EdgeS002G028082F03LogH2 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH2 = N3.frac (11183390624430854331368319261975421368806485047801324713967312863552681368928) (55850884080117387869667158503927526756467347106685550801741210689153125610265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH3 = N3.frac (304087097825962731503702912306014087786698933656551) (2125871159881624566657654200257443910642253786523357) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2125871159881624566657654200257443910642253786523357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11170176816023477573933431700785505351293469421337110160348242137830625122053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (304087097825962731503702912306014087786698933656551 : Int) * (11170176816023477573933431700785505351293469421337110160348242137830625122053 : Int) = (2642761681475351486977512237983203502603125292842910723814145144411249375 : Int) * 5254399714724701104237129 * 2125871159881624566657654200257443910642253786523357 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH3) = N3.frac (2642761681475351486977512237983203502603125292842910723814145144411249375) (11170176816023477573933431700785505351293469421337110160348242137830625122053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11170176816023477573933431700785505351293469421337110160348242137830625122053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55850884080117387869667158503927526756467347106685550801741210689153125610265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11170176816023477573933431700785505351293469421337110160348242137830625122053 + (2642761681475351486977512237983203502603125292842910723814145144411249375 : Int) * 5) * (55850884080117387869667158503927526756467347106685550801741210689153125610265 : Int) = (11183390624430854331368319261975421368806485047801324713967312863552681368928 : Int) * 5 * 11170176816023477573933431700785505351293469421337110160348242137830625122053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH3)) = N3.frac (11183390624430854331368319261975421368806485047801324713967312863552681368928) (55850884080117387869667158503927526756467347106685550801741210689153125610265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55850884080117387869667158503927526756467347106685550801741210689153125610265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55850884080117387869667158503927526756467347106685550801741210689153125610265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11183390624430854331368319261975421368806485047801324713967312863552681368928 : Int) * 55850884080117387869667158503927526756467347106685550801741210689153125610265 = (11183390624430854331368319261975421368806485047801324713967312863552681368928 : Int) * 55850884080117387869667158503927526756467347106685550801741210689153125610265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH3)) = q11EdgeS002G028082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 2 3 q11EdgeS002G028082F03LogH3 q11EdgeS002G028082F03LogH2 q11EdgeS002G028082F03LogH3_exact hBridge32
theorem q11EdgeS002G028082F03LogH1_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 1 5 = q11EdgeS002G028082F03LogH1 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH1 = N3.frac (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279) (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH2 = N3.frac (11183390624430854331368319261975421368806485047801324713967312863552681368928) (55850884080117387869667158503927526756467347106685550801741210689153125610265) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55850884080117387869667158503927526756467347106685550801741210689153125610265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (11183390624430854331368319261975421368806485047801324713967312863552681368928 : Int) * (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) = (19438533513928770503440497719655893357214039553493636087966148277537689117624077993459886676684000 : Int) * 5254399714724701104237129 * 55850884080117387869667158503927526756467347106685550801741210689153125610265 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH2) = N3.frac (19438533513928770503440497719655893357214039553493636087966148277537689117624077993459886676684000) (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 + (19438533513928770503440497719655893357214039553493636087966148277537689117624077993459886676684000 : Int) * 3) * (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) = (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279 : Int) * 3 * 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH2)) = N3.frac (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279) (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279 : Int) * 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 = (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279 : Int) * 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH2)) = q11EdgeS002G028082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 1 4 q11EdgeS002G028082F03LogH2 q11EdgeS002G028082F03LogH1 q11EdgeS002G028082F03LogH2_exact hBridge32
theorem q11EdgeS002G028082F03LogH0_exact : hsum (q11EdgeS002G028082F03LogY ^ 2) 0 6 = q11EdgeS002G028082F03LogH0 := by
  have hBridge1 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt2 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge6 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge8 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082F03LogH0 = N3.frac (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348) (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082F03LogH1 = N3.frac (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279) (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837) := rfl
  have hInt19 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8690805037009085655625 : Int) * (19583629825360005655455916940920163787650210499085929749488103358012944662022587675895320603703119279 : Int) * (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) = (170197508729160097605265469384636115724269251878359467603232810970382305207053479280936495034987503879099221964507292294375 : Int) * 5254399714724701104237129 * 58692573875538230654857429329601523682878989378597308340200411629206220918714890793705582151079305837 := rfl
  have hBridge23 : ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH1) = N3.frac (170197508729160097605265469384636115724269251878359467603232810970382305207053479280936495034987503879099221964507292294375) (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 + (170197508729160097605265469384636115724269251878359467603232810970382305207053479280936495034987503879099221964507292294375 : Int) * 1) * (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) = (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348 : Int) * 1 * 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH1)) = N3.frac (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348) (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348 : Int) * 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 = (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348 : Int) * 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082F03LogY ^ 2) * q11EdgeS002G028082F03LogH1)) = q11EdgeS002G028082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 0 5 q11EdgeS002G028082F03LogH1 q11EdgeS002G028082F03LogH0 q11EdgeS002G028082F03LogH1_exact hBridge32
theorem q11EdgeS002G028082F03LogP0_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F03LogP0 := by
  have hBridge1 : q11EdgeS002G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082F03LogP1_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F03LogP1 := by
  have hBridge1 : q11EdgeS002G028082F03LogP1 = N3.frac (8690805037009085655625) (5254399714724701104237129) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8690805037009085655625 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 1 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP0 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8690805037009085655625 : Int) * 5254399714724701104237129 = (8690805037009085655625 : Int) * 5254399714724701104237129 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP0 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 0 q11EdgeS002G028082F03LogP0 q11EdgeS002G028082F03LogP1 q11EdgeS002G028082F03LogP0_exact hBridge19
theorem q11EdgeS002G028082F03LogP2_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F03LogP2 := by
  have hBridge1 : q11EdgeS002G028082F03LogP2 = N3.frac (75530092191302494692340477315388136094140625) (27608716362099020346203301302044726112237062162641) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP1 = N3.frac (8690805037009085655625) (5254399714724701104237129) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27608716362099020346203301302044726112237062162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8690805037009085655625 : Int) * (8690805037009085655625 : Int) * (27608716362099020346203301302044726112237062162641 : Int) = (75530092191302494692340477315388136094140625 : Int) * 5254399714724701104237129 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP1 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (75530092191302494692340477315388136094140625) (27608716362099020346203301302044726112237062162641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27608716362099020346203301302044726112237062162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27608716362099020346203301302044726112237062162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75530092191302494692340477315388136094140625 : Int) * 27608716362099020346203301302044726112237062162641 = (75530092191302494692340477315388136094140625 : Int) * 27608716362099020346203301302044726112237062162641 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP1 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 1 q11EdgeS002G028082F03LogP1 q11EdgeS002G028082F03LogP2 q11EdgeS002G028082F03LogP1_exact hBridge19
theorem q11EdgeS002G028082F03LogP3_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F03LogP3 := by
  have hBridge1 : q11EdgeS002G028082F03LogP3 = N3.frac (656417305661932328869833061658537446679134591054090119299072265625) (145067231376928280180953658451759809757058044432949482601925222569228897689) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP2 = N3.frac (75530092191302494692340477315388136094140625) (27608716362099020346203301302044726112237062162641) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (27608716362099020346203301302044726112237062162641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145067231376928280180953658451759809757058044432949482601925222569228897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75530092191302494692340477315388136094140625 : Int) * (8690805037009085655625 : Int) * (145067231376928280180953658451759809757058044432949482601925222569228897689 : Int) = (656417305661932328869833061658537446679134591054090119299072265625 : Int) * 27608716362099020346203301302044726112237062162641 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP2 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (656417305661932328869833061658537446679134591054090119299072265625) (145067231376928280180953658451759809757058044432949482601925222569228897689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145067231376928280180953658451759809757058044432949482601925222569228897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145067231376928280180953658451759809757058044432949482601925222569228897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656417305661932328869833061658537446679134591054090119299072265625 : Int) * 145067231376928280180953658451759809757058044432949482601925222569228897689 = (656417305661932328869833061658537446679134591054090119299072265625 : Int) * 145067231376928280180953658451759809757058044432949482601925222569228897689 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP2 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 2 q11EdgeS002G028082F03LogP2 q11EdgeS002G028082F03LogP3 q11EdgeS002G028082F03LogP2_exact hBridge19
theorem q11EdgeS002G028082F03LogP4_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F03LogP4 := by
  have hBridge1 : q11EdgeS002G028082F03LogP4 = N3.frac (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625) (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP3 = N3.frac (656417305661932328869833061658537446679134591054090119299072265625) (145067231376928280180953658451759809757058044432949482601925222569228897689) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (145067231376928280180953658451759809757058044432949482601925222569228897689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656417305661932328869833061658537446679134591054090119299072265625 : Int) * (8690805037009085655625 : Int) * (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 : Int) = (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625 : Int) * 145067231376928280180953658451759809757058044432949482601925222569228897689 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP3 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625) (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625 : Int) * 762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 = (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625 : Int) * 762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP3 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 3 q11EdgeS002G028082F03LogP3 q11EdgeS002G028082F03LogP4 q11EdgeS002G028082F03LogP3_exact hBridge19
theorem q11EdgeS002G028082F03LogP5_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F03LogP5 := by
  have hBridge1 : q11EdgeS002G028082F03LogP5 = N3.frac (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625) (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP4 = N3.frac (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625) (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5704794826426654084480620369423314364301610689315514965023650824092418490112457275390625 : Int) * (8690805037009085655625 : Int) * (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 : Int) = (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625 : Int) * 762241219162834164348797783501318489388038823098666342080524826353327544398894685632540027936094881 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP4 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625) (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625 : Int) * 4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 = (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625 : Int) * 4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP4 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 4 q11EdgeS002G028082F03LogP4 q11EdgeS002G028082F03LogP5 q11EdgeS002G028082F03LogP4_exact hBridge19
theorem q11EdgeS002G028082F03LogP6_exact : (q11EdgeS002G028082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F03LogP6 := by
  have hBridge1 : q11EdgeS002G028082F03LogP6 = N3.frac (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625) (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721) := rfl
  have hBridge2 : q11EdgeS002G028082F03LogP5 = N3.frac (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625) (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649) := rfl
  have hBridge3 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hInt4 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge8 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge10 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge9.trans hBridge8
  have hInt11 : (4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49579259612612137829664993263801531836169831680076479768632363042093330378749229552986684146904850006103515625 : Int) * (8690805037009085655625 : Int) * (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 : Int) = (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625 : Int) * 4005120044520604205806113442604516686597447791429537193173896269676785561826752075151564434214369147482101419993906867036649 * 5254399714724701104237129 := rfl
  have hBridge15 : (q11EdgeS002G028082F03LogP5 * (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625) (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625 : Int) * 21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 = (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625 : Int) * 21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 := rfl
  have hBridge19 : (q11EdgeS002G028082F03LogP5 * (q11EdgeS002G028082F03LogY ^ 2)) = q11EdgeS002G028082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03LogY ^ 2) 5 q11EdgeS002G028082F03LogP5 q11EdgeS002G028082F03LogP6 q11EdgeS002G028082F03LogP5_exact hBridge19
def q11EdgeS002G028082F03LogPositive : QI := ⟨((975024844477 : Rat) / 274877906944), ((1950049688955 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082F03LogPositive_exact : logPos q11EdgeS002G028082F03LogArgument q11EdgeS002G028082F03LogK = q11EdgeS002G028082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082F03LogArgument q11EdgeS002G028082F03LogK q11EdgeS002G028082F03LogDown q11EdgeS002G028082F03LogUp q11EdgeS002G028082F03LogY q11EdgeS002G028082F03LogH0 q11EdgeS002G028082F03LogP6 q11EdgeS002G028082F03LogPositive
    q11EdgeS002G028082F03LogDown_exact q11EdgeS002G028082F03LogUp_exact q11EdgeS002G028082F03LogY_exact q11EdgeS002G028082F03LogH0_exact q11EdgeS002G028082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03LogDown = N3.frac (1192736115101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082F03LogUp = N3.frac (596368057551) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G028082F03LogY = N3.frac (93224487325) (2292247742877) := rfl
  have hBridge7 : q11EdgeS002G028082F03LogH0 = N3.frac (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348) (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973) := rfl
  have hBridge8 : q11EdgeS002G028082F03LogP6 = N3.frac (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625) (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192736115101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192736115100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2292247742877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2292247742876 rfl
  have hInt15 : (0 : Int) * 2292247742877 ≤ (93224487325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93224487325 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G028082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93224487325 : Int) * (308564440936815683944676000549932420983727749191952723341993245576082870565866963265951397929541411860000908561495336054116348 : Int) * (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) = (28765761813059884853761653814498868009604091585795975649194880962443149890217280294622926700348564593005259374679605939023584998201289100 : Int) * 2292247742877 * 308394243428086523847070735080547784868003479940074363874390012765112488260659909786670461434506424356121809339530828761821973 := rfl
  have hBridge21 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0) = N3.frac (28765761813059884853761653814498868009604091585795975649194880962443149890217280294622926700348564593005259374679605939023584998201289100) (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (28765761813059884853761653814498868009604091585795975649194880962443149890217280294622926700348564593005259374679605939023584998201289100 : Int) * (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) = (57531523626119769707523307628997736019208183171591951298389761924886299780434560589245853400697129186010518749359211878047169996402578200 : Int) * 1 * 706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) = N3.frac (57531523626119769707523307628997736019208183171591951298389761924886299780434560589245853400697129186010518749359211878047169996402578200) (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48239211336965938568188299792704856608673657428863075560999329262184023707106960599984399808845185687866455871639253780275791097289069199780654815244253209194317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93224487325 : Int) * (430883679172470696256373436270632793688013477449261755928118125396277432007569359337896599295801228095143338713955938816070556640625 : Int) * (48239211336965938568188299792704856608673657428863075560999329262184023707106960599984399808845185687866455871639253780275791097289069199780654815244253209194317 : Int) = (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 2292247742877 * 21044501619367244924961180742004587869689189061112250734372796851091447544198196489584580638875598668851281537899614984782839740554761880234029540721 := rfl
  have hBridge31 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) = N3.frac (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125) (48239211336965938568188299792704856608673657428863075560999329262184023707106960599984399808845185687866455871639253780275791097289069199780654815244253209194317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2292247742877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93224487325 : Int) * (93224487325 : Int) * (5254399714724701104237129 : Int) = (8690805037009085655625 : Int) * 2292247742877 * 2292247742877 := rfl
  have hBridge36 : (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) = N3.frac (8690805037009085655625) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G028082F03LogY ^ 2) = (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogY) := pow_two q11EdgeS002G028082F03LogY
  have hBridge38 : (q11EdgeS002G028082F03LogY ^ 2) = N3.frac (8690805037009085655625) (5254399714724701104237129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5254399714724701104237129 - (8690805037009085655625 : Int) * 1) * (5254399714724701104237129 : Int) = (5245708909687692018581504 : Int) * 1 * 5254399714724701104237129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2)) = N3.frac (5245708909687692018581504) (5254399714724701104237129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48239211336965938568188299792704856608673657428863075560999329262184023707106960599984399808845185687866455871639253780275791097289069199780654815244253209194317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5254399714724701104237129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48159423425191012839669654892092267187197207691372411570600259860322267792935561175939313571675982469024656329429934516847356814102757282425096051184893733896192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5245708909687692018581504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 5254399714724701104237129 * (48159423425191012839669654892092267187197207691372411570600259860322267792935561175939313571675982469024656329429934516847356814102757282425096051184893733896192 : Int) = (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 48239211336965938568188299792704856608673657428863075560999329262184023707106960599984399808845185687866455871639253780275791097289069199780654815244253209194317 * (5245708909687692018581504 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))) = N3.frac (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125) (48159423425191012839669654892092267187197207691372411570600259860322267792935561175939313571675982469024656329429934516847356814102757282425096051184893733896192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48159423425191012839669654892092267187197207691372411570600259860322267792935561175939313571675982469024656329429934516847356814102757282425096051184893733896192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * (24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 : Int) = (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 1 * 48159423425191012839669654892092267187197207691372411570600259860322267792935561175939313571675982469024656329429934516847356814102757282425096051184893733896192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2)))) = N3.frac (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125) (24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G028082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G028082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G028082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G028082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596368057551 : Int) * 1099511627776 - (1192736115101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192736115101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192736115101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192736115101 : Int) = (1 : Int) * 1099511627776 * (1192736115101 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) / q11EdgeS002G028082F03LogDown) = N3.frac (1) (1192736115101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((57531523626119769707523307628997736019208183171591951298389761924886299780434560589245853400697129186010518749359211878047169996402578200 : Int) * 24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 - (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321) * (618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464 : Int) = (50298937678907404080714496454061438980823008002806417676322260237575490857171274404133388654325965567198742308204413501612847849150526350350086591917391496096925 : Int) * 706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 * 24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) = N3.frac (50298937678907404080714496454061438980823008002806417676322260237575490857171274404133388654325965567198742308204413501612847849150526350350086591917391496096925) (618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G028082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((50298937678907404080714496454061438980823008002806417676322260237575490857171274404133388654325965567198742308204413501612847849150526350350086591917391496096925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464) * (58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000 : Int) = (209072391564535813458425466308860447916327735250135883438814666978522519114191864317907471909260372656580816473123824071100568764554583196673153647074790106738864488663850797069 : Int) * 618045933956617998109093904448517428902364165372612615156036668207469103342673035091221190836508441685816422894350826299541079114318718457788732656872802918334464 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogK : Rat) * L2.lo)) = N3.frac (209072391564535813458425466308860447916327735250135883438814666978522519114191864317907471909260372656580816473123824071100568764554583196673153647074790106738864488663850797069) (58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((57531523626119769707523307628997736019208183171591951298389761924886299780434560589245853400697129186010518749359211878047169996402578200 : Int) * 24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 + (40168910087563360912086210360078302144897552432897875896128091792108026062373199043654111913212025514275124073997367218767245113849639892578125 : Int) * 706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321) * (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) = (150896813036722218428155642846941897403745419460477783343189855378999360575239959197036179568450549424329461559265169703207650943046130741206007308596717945322025 : Int) * 706916008414291425155508927216546882652423152270016807810602095506020318786502837843017807804255426792876155495812880359443610239352836321 * 24079711712595506419834827446046133593598603845686205785300129930161133896467780587969656785837991234512328164714967258423678407051378641212548025592446866948096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) = N3.frac (150896813036722218428155642846941897403745419460477783343189855378999360575239959197036179568450549424329461559265169703207650943046130741206007308596717945322025) (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192736115101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((150896813036722218428155642846941897403745419460477783343189855378999360575239959197036179568450549424329461559265169703207650943046130741206007308596717945322025 : Int) * 1192736115101 + (1 : Int) * 1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392) * (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) = (150896813038276743170380663001850642392740549404051751816356165958668789496720881227269535904960989189559485560650603433067607159918768708941913184668928355826217 : Int) * 1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 * 1192736115101 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) / q11EdgeS002G028082F03LogDown)) = N3.frac (150896813038276743170380663001850642392740549404051751816356165958668789496720881227269535904960989189559485560650603433067607159918768708941913184668928355826217) (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G028082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((150896813038276743170380663001850642392740549404051751816356165958668789496720881227269535904960989189559485560650603433067607159918768708941913184668928355826217 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392) * (176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000 : Int) = (627217174693755691998192416711559790272831542348075369224842137811343038199713998566475464290033466680215660373902663996588402723477368445723269687145651624042188653164736980953 : Int) * 1854137801869853994327281713345552286707092496117837845468110004622407310028019105273663572509525325057449268683052478898623237342956155373366197970618408755003392 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) / q11EdgeS002G028082F03LogDown)) + ((q11EdgeS002G028082F03LogK : Rat) * L2.hi)) = N3.frac (627217174693755691998192416711559790272831542348075369224842137811343038199713998566475464290033466680215660373902663996588402723477368445723269687145651624042188653164736980953) (176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900099377908 : Int) * 58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000 ≤ (209072391564535813458425466308860447916327735250135883438814666978522519114191864317907471909260372656580816473123824071100568764554583196673153647074790106738864488663850797069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56286765947772621094274769999955598363548813864994126693491909768402934459253454434700004006310841833399922157531504082237766843205985845503323753687673801472489173731239788544 rfl
  have hInt114 : (209072391564535813458425466308860447916327735250135883438814666978522519114191864317907471909260372656580816473123824071100568764554583196673153647074790106738864488663850797069 : Int) * 1099511627776 < ((3900099377908 : Int)+1) * 58941453357374000368985548443652861490475098168622266307452837773081693968074134358522528728152126473027841844019968633607967292243835302142022386252670566400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2654687409601379274710778443697263126926284303628139613960928004678759508820679923822524721841284639627919686488464551370200449037849456638698632564996764927510826268760211455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogK : Rat) * L2.lo))) = N3.frac (3900099377908) 1099511627776 := root129_rdn_cert (3900099377908 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900099377910 : Int)-1) * 176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000 < (627217174693755691998192416711559790272831542348075369224842137811343038199713998566475464290033466680215660373902663996588402723477368445723269687145651624042188653164736980953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155040321004020320681285363181161586870808369230764894127667275527339786076977089616988825366050861939141641547326429175829202981027667980977111231180789966037051810536937750527 rfl
  have hInt118 : (627217174693755691998192416711559790272831542348075369224842137811343038199713998566475464290033466680215660373902663996588402723477368445723269687145651624042188653164736980953 : Int) * 1099511627776 ≤ (3900099377910 : Int) * 176824360072122001106956645330958584471425294505866798922358513319245081904222403075567586184456379419083525532059905900823901876731505906426067158758011699200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21784039068101680425671282149796997600616925275101904794691237791905295827245313458578760818405517479941883984733476724994698895703837925448955927577221733162948189463062249472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) / q11EdgeS002G028082F03LogDown)) + ((q11EdgeS002G028082F03LogK : Rat) * L2.hi))) = N3.frac (3900099377910) 1099511627776 := root129_rup_cert (3900099377910 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G028082F03LogPositive.lo = N3.frac (975024844477) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G028082F03LogPositive.hi = N3.frac (1950049688955) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900099377908 : Int) * 274877906944 = (975024844477 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogK : Rat) * L2.lo))) = q11EdgeS002G028082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900099377910 : Int) * 549755813888 = (1950049688955 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G028082F03LogY * q11EdgeS002G028082F03LogP6) / ((1 : Rat) - (q11EdgeS002G028082F03LogY ^ 2))))) + ((q11EdgeS002G028082F03LogUp - q11EdgeS002G028082F03LogDown) / q11EdgeS002G028082F03LogDown)) + ((q11EdgeS002G028082F03LogK : Rat) * L2.hi))) = q11EdgeS002G028082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G028082F03LogValue : QI := ⟨((975024844477 : Rat) / 274877906944), ((1950049688955 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082F03LogValue_exact : logI q11EdgeS002G028082F03LogArgument = q11EdgeS002G028082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082F03LogArgument q11EdgeS002G028082F03LogK q11EdgeS002G028082F03LogPositive q11EdgeS002G028082F03LogValue q11EdgeS002G028082F03LogK_exact q11EdgeS002G028082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03LogArgument = N3.frac (214830919409665188172390168258833138234361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (214830919409665188172390168258833138234361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214830919409665188172390168258833138234360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F03LogPositive.lo = N3.frac (975024844477) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G028082F03LogPositive.hi = N3.frac (1950049688955) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082F03LogValue.lo = N3.frac (975024844477) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G028082F03LogValue.hi = N3.frac (1950049688955) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (975024844477 : Int) * 274877906944 = (975024844477 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G028082F03LogPositive.lo = q11EdgeS002G028082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1950049688955 : Int) * 549755813888 = (1950049688955 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082F03LogPositive.hi = q11EdgeS002G028082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082F03AtanMagnitude : Rat := ((463258276183839756981 : Rat) / 14922766393750000000)
def q11EdgeS002G028082F03AtanReduced : Rat := ((14922766393750000000 : Rat) / 463258276183839756981)
def q11EdgeS002G028082F03AtanRatio : Rat := ((14922766393750000000 : Rat) / 463258276183839756981)
def q11EdgeS002G028082F03AtanDown : Rat := ((17709079375 : Rat) / 549755813888)
def q11EdgeS002G028082F03AtanUp : Rat := ((35418158751 : Rat) / 1099511627776)
def q11EdgeS002G028082F03AtanIndex : Nat := 0
theorem q11EdgeS002G028082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082F03AtanArgument = q11EdgeS002G028082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082F03AtanArgument = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (463258276183839756981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463258276183839756981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082F03AtanMagnitude = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (463258276183839756981 : Int) * 14922766393750000000 = (463258276183839756981 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082F03AtanArgument = q11EdgeS002G028082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082F03AtanMagnitude = q11EdgeS002G028082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G028082F03AtanMagnitude = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (463258276183839756981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448335509790089756980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (463258276183839756981 : Int) = (14922766393750000000 : Int) * 1 * (463258276183839756981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082F03AtanMagnitude) = N3.frac (14922766393750000000) (463258276183839756981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082F03AtanReduced = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hInt14 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 463258276183839756981 = (14922766393750000000 : Int) * 463258276183839756981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082F03AtanMagnitude) = q11EdgeS002G028082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082F03AtanIndex_exact : atIdx q11EdgeS002G028082F03AtanReduced = q11EdgeS002G028082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G028082F03AtanReduced = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (463258276183839756981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 463258276183839756980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (14922766393750000000 : Int) * 8 < (1 : Int) * 463258276183839756981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343876145033839756980 rfl
  have hBridge13 : q11EdgeS002G028082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G028082F03AtanIndex]
theorem q11EdgeS002G028082F03AtanRatio_exact : (q11EdgeS002G028082F03AtanReduced - (q11EdgeS002G028082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082F03AtanReduced * ((q11EdgeS002G028082F03AtanIndex : Rat) / 4)) = q11EdgeS002G028082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G028082F03AtanReduced = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G028082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G028082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G028082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 1 - (0 : Int) * 463258276183839756981) * (463258276183839756981 : Int) = (14922766393750000000 : Int) * 463258276183839756981 * 1 := rfl
  have hBridge16 : (q11EdgeS002G028082F03AtanReduced - ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (14922766393750000000) (463258276183839756981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 463258276183839756981 * 1 := rfl
  have hBridge22 : (q11EdgeS002G028082F03AtanReduced * ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082F03AtanReduced * ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (14922766393750000000 : Int) * 1 * (463258276183839756981 : Int) = (14922766393750000000 : Int) * 463258276183839756981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F03AtanReduced - ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F03AtanReduced * ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14922766393750000000) (463258276183839756981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082F03AtanRatio = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hInt35 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (463258276183839756981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (14922766393750000000 : Int) * 463258276183839756981 = (14922766393750000000 : Int) * 463258276183839756981 := rfl
  have hBridge38 : ((q11EdgeS002G028082F03AtanReduced - ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082F03AtanReduced * ((q11EdgeS002G028082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082F03AtanDown_exact : rdn q11EdgeS002G028082F03AtanRatio = q11EdgeS002G028082F03AtanDown := by
  have hBridge1 : q11EdgeS002G028082F03AtanRatio = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hInt2 : 0 < (463258276183839756981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35418158750 : Int) * 463258276183839756981 ≤ (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382471155485521266250 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 < ((35418158750 : Int)+1) * 463258276183839756981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80787120698318490730 rfl
  have hBridge5 : (rdn q11EdgeS002G028082F03AtanRatio) = N3.frac (35418158750) 1099511627776 := root129_rdn_cert (35418158750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35418158750 : Int) * 549755813888 = (17709079375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082F03AtanRatio) = q11EdgeS002G028082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082F03AtanUp_exact : rup q11EdgeS002G028082F03AtanRatio = q11EdgeS002G028082F03AtanUp := by
  have hBridge1 : q11EdgeS002G028082F03AtanRatio = N3.frac (14922766393750000000) (463258276183839756981) := rfl
  have hInt2 : 0 < (463258276183839756981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35418158751 : Int)-1) * 463258276183839756981 < (14922766393750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382471155485521266249 rfl
  have hInt4 : (14922766393750000000 : Int) * 1099511627776 ≤ (35418158751 : Int) * 463258276183839756981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80787120698318490731 rfl
  have hBridge5 : (rup q11EdgeS002G028082F03AtanRatio) = N3.frac (35418158751) 1099511627776 := root129_rup_cert (35418158751 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082F03AtanUp = N3.frac (35418158751) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35418158751 : Int) * 1099511627776 = (35418158751 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082F03AtanRatio) = q11EdgeS002G028082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082F03AtanH0 : Rat := ((1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G028082F03AtanH1 : Rat := ((1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G028082F03AtanH2 : Rat := ((19117472299245666327562446961116929797066938783062707921228067174873601637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G028082F03AtanH3 : Rat := ((9035749266336708897523449384765826274832419719039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G028082F03AtanH4 : Rat := ((3321723500509439776926359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082F03AtanP1 : Rat := ((313611492310050390625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082F03AtanP2 : Rat := ((98352168108936795294309369726715087890625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082F03AtanP3 : Rat := ((30844370212572615046938461484011032895655601561069488525390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082F03AtanP4 : Rat := ((9673148971728563996202274519666256864321771464832275541603588499128818511962890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082F03AtanP5 : Rat := ((3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082F03AtanP6 : Rat := ((951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082F03AtanH6_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 6 0 = q11EdgeS002G028082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082F03AtanH5_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 5 1 = q11EdgeS002G028082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-313611492310050390625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH6)) = q11EdgeS002G028082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 5 0 q11EdgeS002G028082F03AtanH6 q11EdgeS002G028082F03AtanH5 q11EdgeS002G028082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6d4d52ebb1c66ebc : q11EdgeS002G028082F03AtanH4 = N3.frac (3321723500509439776926359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanH4_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 4 2 = q11EdgeS002G028082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH4 = N3.frac (3321723500509439776926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d4d52ebb1c66ebc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-313611492310050390625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-313611492310050390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH5) = N3.frac (-313611492310050390625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-313611492310050390625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321723500509439776926359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH5)) = N3.frac (3321723500509439776926359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321723500509439776926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321723500509439776926359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH5)) = q11EdgeS002G028082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 4 1 q11EdgeS002G028082F03AtanH5 q11EdgeS002G028082F03AtanH4 q11EdgeS002G028082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_18e98ee70b57bfe3 : q11EdgeS002G028082F03AtanH3 = N3.frac (9035749266336708897523449384765826274832419719039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanH3_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 3 3 = q11EdgeS002G028082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH3 = N3.frac (9035749266336708897523449384765826274832419719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18e98ee70b57bfe3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH4 = N3.frac (3321723500509439776926359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d4d52ebb1c66ebc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-313611492310050390625 : Int) * (3321723500509439776926359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1041730664036129837407216809453558469808984375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH4) = N3.frac (-1041730664036129837407216809453558469808984375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1041730664036129837407216809453558469808984375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9035749266336708897523449384765826274832419719039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH4)) = N3.frac (9035749266336708897523449384765826274832419719039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9035749266336708897523449384765826274832419719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9035749266336708897523449384765826274832419719039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH4)) = q11EdgeS002G028082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 3 2 q11EdgeS002G028082F03AtanH4 q11EdgeS002G028082F03AtanH3 q11EdgeS002G028082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1fd22dd91b25fe71 : q11EdgeS002G028082F03AtanH2 = N3.frac (19117472299245666327562446961116929797066938783062707921228067174873601637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanH2_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 2 4 = q11EdgeS002G028082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH2 = N3.frac (19117472299245666327562446961116929797066938783062707921228067174873601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1fd22dd91b25fe71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH3 = N3.frac (9035749266336708897523449384765826274832419719039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18e98ee70b57bfe3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-313611492310050390625 : Int) * (9035749266336708897523449384765826274832419719039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2833714811555298241339257822996951425507057558720721936489994699609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH3) = N3.frac (-2833714811555298241339257822996951425507057558720721936489994699609375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2833714811555298241339257822996951425507057558720721936489994699609375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19117472299245666327562446961116929797066938783062707921228067174873601637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH3)) = N3.frac (19117472299245666327562446961116929797066938783062707921228067174873601637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19117472299245666327562446961116929797066938783062707921228067174873601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19117472299245666327562446961116929797066938783062707921228067174873601637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH3)) = q11EdgeS002G028082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 2 3 q11EdgeS002G028082F03AtanH3 q11EdgeS002G028082F03AtanH2 q11EdgeS002G028082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_834175f3d0490f01 : q11EdgeS002G028082F03AtanH1 = N3.frac (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanH1_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 1 5 = q11EdgeS002G028082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH1 = N3.frac (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834175f3d0490f01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH2 = N3.frac (19117472299245666327562446961116929797066938783062707921228067174873601637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1fd22dd91b25fe71
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-313611492310050390625 : Int) * (19117472299245666327562446961116929797066938783062707921228067174873601637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-1199091803392496729132951090469178444898513633102053301939621468767075815615302555310497890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH2) = N3.frac (-1199091803392496729132951090469178444898513633102053301939621468767075815615302555310497890625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-1199091803392496729132951090469178444898513633102053301939621468767075815615302555310497890625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH2)) = N3.frac (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH2)) = q11EdgeS002G028082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 1 4 q11EdgeS002G028082F03AtanH2 q11EdgeS002G028082F03AtanH1 q11EdgeS002G028082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2d985a7d0d6c57b1 : q11EdgeS002G028082F03AtanH0 = N3.frac (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanH0_exact : hsum (-q11EdgeS002G028082F03AtanDown ^ 2) 0 6 = q11EdgeS002G028082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge8 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (-313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082F03AtanH0 = N3.frac (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d985a7d0d6c57b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082F03AtanH1 = N3.frac (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_834175f3d0490f01
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-313611492310050390625 : Int) * (1926195460140866210431999916585962612466135645212158844579961204339564004869259568754471697743551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-604077032735621237262742644454704305289167723556138643171984007356613177649371023144269782147971057088986918624609375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH1) = N3.frac (-604077032735621237262742644454704305289167723556138643171984007356613177649371023144269782147971057088986918624609375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-604077032735621237262742644454704305289167723556138643171984007356613177649371023144269782147971057088986918624609375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH1)) = N3.frac (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082F03AtanDown ^ 2)) * q11EdgeS002G028082F03AtanH1)) = q11EdgeS002G028082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082F03AtanDown ^ 2) 0 5 q11EdgeS002G028082F03AtanH1 q11EdgeS002G028082F03AtanH0 q11EdgeS002G028082F03AtanH1_exact hBridge33
theorem q11EdgeS002G028082F03AtanP0_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e6faf3dd7fb838c3 : q11EdgeS002G028082F03AtanP1 = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP1_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP1 = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6faf3dd7fb838c3
  have hBridge2 : q11EdgeS002G028082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP0 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (313611492310050390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (313611492310050390625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP0 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 0 q11EdgeS002G028082F03AtanP0 q11EdgeS002G028082F03AtanP1 q11EdgeS002G028082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0bf0b03435d416e1 : q11EdgeS002G028082F03AtanP2 = N3.frac (98352168108936795294309369726715087890625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP2_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP2 = N3.frac (98352168108936795294309369726715087890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0bf0b03435d416e1
  have hBridge2 : q11EdgeS002G028082F03AtanP1 = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e6faf3dd7fb838c3
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (313611492310050390625 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (98352168108936795294309369726715087890625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP1 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (98352168108936795294309369726715087890625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98352168108936795294309369726715087890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (98352168108936795294309369726715087890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP1 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 1 q11EdgeS002G028082F03AtanP1 q11EdgeS002G028082F03AtanP2 q11EdgeS002G028082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cc7347e40d961e5f : q11EdgeS002G028082F03AtanP3 = N3.frac (30844370212572615046938461484011032895655601561069488525390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP3_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP3 = N3.frac (30844370212572615046938461484011032895655601561069488525390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc7347e40d961e5f
  have hBridge2 : q11EdgeS002G028082F03AtanP2 = N3.frac (98352168108936795294309369726715087890625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0bf0b03435d416e1
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98352168108936795294309369726715087890625 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (30844370212572615046938461484011032895655601561069488525390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP2 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (30844370212572615046938461484011032895655601561069488525390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30844370212572615046938461484011032895655601561069488525390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (30844370212572615046938461484011032895655601561069488525390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP2 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 2 q11EdgeS002G028082F03AtanP2 q11EdgeS002G028082F03AtanP3 q11EdgeS002G028082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fda9ffca0ef0729 : q11EdgeS002G028082F03AtanP4 = N3.frac (9673148971728563996202274519666256864321771464832275541603588499128818511962890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP4_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP4 = N3.frac (9673148971728563996202274519666256864321771464832275541603588499128818511962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fda9ffca0ef0729
  have hBridge2 : q11EdgeS002G028082F03AtanP3 = N3.frac (30844370212572615046938461484011032895655601561069488525390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cc7347e40d961e5f
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30844370212572615046938461484011032895655601561069488525390625 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (9673148971728563996202274519666256864321771464832275541603588499128818511962890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP3 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (9673148971728563996202274519666256864321771464832275541603588499128818511962890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9673148971728563996202274519666256864321771464832275541603588499128818511962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (9673148971728563996202274519666256864321771464832275541603588499128818511962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP3 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 3 q11EdgeS002G028082F03AtanP3 q11EdgeS002G028082F03AtanP4 q11EdgeS002G028082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3ff30b4147324e3c : q11EdgeS002G028082F03AtanP5 = N3.frac (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP5_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP5 = N3.frac (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ff30b4147324e3c
  have hBridge2 : q11EdgeS002G028082F03AtanP4 = N3.frac (9673148971728563996202274519666256864321771464832275541603588499128818511962890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fda9ffca0ef0729
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9673148971728563996202274519666256864321771464832275541603588499128818511962890625 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP4 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP4 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 4 q11EdgeS002G028082F03AtanP4 q11EdgeS002G028082F03AtanP5 q11EdgeS002G028082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8cedb3c81a52ad81 : q11EdgeS002G028082F03AtanP6 = N3.frac (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanP6_exact : (q11EdgeS002G028082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G028082F03AtanP6 = N3.frac (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cedb3c81a52ad81
  have hBridge2 : q11EdgeS002G028082F03AtanP5 = N3.frac (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3ff30b4147324e3c
  have hBridge3 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17709079375 : Int) * (17709079375 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (313611492310050390625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082F03AtanDown ^ 2) = (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanDown) := pow_two q11EdgeS002G028082F03AtanDown
  have hBridge10 : (q11EdgeS002G028082F03AtanDown ^ 2) = N3.frac (313611492310050390625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3033610684361224391124735994398944388611199502583628330720634943547655526790549629367887973785400390625 : Int) * (313611492310050390625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082F03AtanP5 * (q11EdgeS002G028082F03AtanDown ^ 2)) = N3.frac (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082F03AtanP5 * (q11EdgeS002G028082F03AtanDown ^ 2)) = q11EdgeS002G028082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082F03AtanDown ^ 2) 5 q11EdgeS002G028082F03AtanP5 q11EdgeS002G028082F03AtanP6 q11EdgeS002G028082F03AtanP5_exact hBridge19
def q11EdgeS002G028082F03AtanSeries : QI := ⟨((9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Rat) / (693 * 2 ^ 507)), ((9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G028082F03AtanShifted : QI := ⟨((9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Rat) / (693 * 2 ^ 507)), ((9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS002G028082F03AtanPositive : QI := ⟨((42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Rat) / (66089630126953125 * 2 ^ 507)), ((42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS002G028082F03AtanValue : QI := ⟨((1691702910397 : Rat) / 1099511627776), ((1691702910399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec016ba4be173cc1 : q11EdgeS002G028082F03AtanSeries.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_529520f1dc33bfb7 : q11EdgeS002G028082F03AtanSeries.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanSeries_exact : atser q11EdgeS002G028082F03AtanRatio = q11EdgeS002G028082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082F03AtanRatio q11EdgeS002G028082F03AtanDown q11EdgeS002G028082F03AtanUp q11EdgeS002G028082F03AtanH0 q11EdgeS002G028082F03AtanP6 q11EdgeS002G028082F03AtanSeries
    q11EdgeS002G028082F03AtanDown_exact q11EdgeS002G028082F03AtanUp_exact q11EdgeS002G028082F03AtanH0_exact q11EdgeS002G028082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03AtanDown = N3.frac (17709079375) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082F03AtanUp = N3.frac (35418158751) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082F03AtanH0 = N3.frac (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2d985a7d0d6c57b1
  have hBridge7 : q11EdgeS002G028082F03AtanP6 = N3.frac (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8cedb3c81a52ad81
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17709079375 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17709079375 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G028082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (17709079375 : Int) * (1746953701789752320785737243877114855177607428400127351973670725057749638831794914014301267154507807443966577707463293857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (30936941769444803410385083219713559716331879672127484536210297780161489812949838406000561025202259151082419989468573000812562899375 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) = N3.frac (30936941769444803410385083219713559716331879672127484536210297780161489812949838406000561025202259151082419989468573000812562899375) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17709079375 : Int) * (951375173810236825937791214381058771100776603691463742596627420503065574853805660150460429491658942424692213535308837890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (16847978468409905138080403427651811273963608998915049427578243596990290695916048456428778188664379111827429369441233575344085693359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) = N3.frac (16847978468409905138080403427651811273963608998915049427578243596990290695916048456428778188664379111827429369441233575344085693359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16847978468409905138080403427651811273963608998915049427578243596990290695916048456428778188664379111827429369441233575344085693359375 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1295998343723838856775415648280908559535662230685773032890634122845406976608926804340675245281875316294417643803171813488006591796875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat)) = N3.frac (1295998343723838856775415648280908559535662230685773032890634122845406976608926804340675245281875316294417643803171813488006591796875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((30936941769444803410385083219713559716331879672127484536210297780161489812949838406000561025202259151082419989468573000812562899375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (1295998343723838856775415648280908559535662230685773032890634122845406976608926804340675245281875316294417643803171813488006591796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) - ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat))) = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((30936941769444803410385083219713559716331879672127484536210297780161489812949838406000561025202259151082419989468573000812562899375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (1295998343723838856775415648280908559535662230685773032890634122845406976608926804340675245281875316294417643803171813488006591796875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (9350116921249028782368292748818668412709819934571007375342053301527395201577727826241361201018833109789355252422145982214919429542353650300367014184994375 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) + ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat))) = N3.frac (9350116921249028782368292748818668412709819934571007375342053301527395201577727826241361201018833109789355252422145982214919429542353650300367014184994375) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35418158751 : Int) * 549755813888 - (17709079375 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G028082F03AtanUp - q11EdgeS002G028082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((9350116921249028782368292748818668412709819934571007375342053301527395201577727826241361201018833109789355252422145982214919429542353650300367014184994375 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) + ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F03AtanUp - q11EdgeS002G028082F03AtanDown)) = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G028082F03AtanSeries.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec016ba4be173cc1
  have hBridge52 : q11EdgeS002G028082F03AtanSeries.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_529520f1dc33bfb7
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) - ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat))) = q11EdgeS002G028082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanH0) + ((q11EdgeS002G028082F03AtanDown * q11EdgeS002G028082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G028082F03AtanUp - q11EdgeS002G028082F03AtanDown)) = q11EdgeS002G028082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ee578d816b48d5c9 : q11EdgeS002G028082F03AtanShifted.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1bd31a8ae0a50cab : q11EdgeS002G028082F03AtanShifted.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanShifted_exact : atanS q11EdgeS002G028082F03AtanReduced = q11EdgeS002G028082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082F03AtanReduced q11EdgeS002G028082F03AtanRatio q11EdgeS002G028082F03AtanIndex q11EdgeS002G028082F03AtanSeries q11EdgeS002G028082F03AtanShifted
    q11EdgeS002G028082F03AtanIndex_exact q11EdgeS002G028082F03AtanRatio_exact q11EdgeS002G028082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03AtanSeries.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ec016ba4be173cc1
  have hBridge5 : q11EdgeS002G028082F03AtanSeries.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_529520f1dc33bfb7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G028082F03AtanSeries.lo) = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G028082F03AtanSeries.hi) = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G028082F03AtanShifted.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee578d816b48d5c9
  have hBridge17 : q11EdgeS002G028082F03AtanShifted.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bd31a8ae0a50cab
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G028082F03AtanSeries.lo) = q11EdgeS002G028082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G028082F03AtanSeries.hi) = q11EdgeS002G028082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G028082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d7d13f5a09e9e1f : q11EdgeS002G028082F03AtanPositive.lo = N3.frac (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edc600785b943541 : q11EdgeS002G028082F03AtanPositive.hi = N3.frac (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082F03AtanPositive_exact : atanP q11EdgeS002G028082F03AtanMagnitude = q11EdgeS002G028082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082F03AtanMagnitude q11EdgeS002G028082F03AtanReduced q11EdgeS002G028082F03AtanShifted q11EdgeS002G028082F03AtanPositive
    q11EdgeS002G028082F03AtanReduced_exact q11EdgeS002G028082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03AtanMagnitude = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (463258276183839756981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448335509790089756980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082F03AtanShifted.lo = N3.frac (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee578d816b48d5c9
  have hBridge24 : q11EdgeS002G028082F03AtanShifted.hi = N3.frac (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1bd31a8ae0a50cab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (9350116921513112247379154884603268861958680316636898307088491901081276521526505000924234440123248652931811299298825677437958344296570623828900556875089479 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F03AtanShifted.hi) = N3.frac (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (9350116921249028780572039044417427757219093846053668111825625449796913777991308931977627131438860558973179362461466793830856575231157516805989877954525625 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F03AtanShifted.lo) = N3.frac (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082F03AtanPositive.lo = N3.frac (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d7d13f5a09e9e1f
  have hBridge46 : q11EdgeS002G028082F03AtanPositive.hi = N3.frac (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edc600785b943541
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082F03AtanShifted.hi) = q11EdgeS002G028082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082F03AtanShifted.lo) = q11EdgeS002G028082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082F03AtanValue_exact : atanI q11EdgeS002G028082F03AtanArgument = q11EdgeS002G028082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082F03AtanArgument q11EdgeS002G028082F03AtanMagnitude q11EdgeS002G028082F03AtanPositive q11EdgeS002G028082F03AtanValue
    q11EdgeS002G028082F03AtanMagnitude_exact q11EdgeS002G028082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03AtanArgument = N3.frac (463258276183839756981) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (463258276183839756981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463258276183839756981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082F03AtanPositive.lo = N3.frac (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d7d13f5a09e9e1f
  have hBridge10 : q11EdgeS002G028082F03AtanPositive.hi = N3.frac (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edc600785b943541
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1691702910397 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3383308163346100496884631525090004472693777015103765999402666019562815706804752732152266392089939867133817351638985618034337149864088697945240711843137364784712559624192 rfl
  have hInt13 : (42605473169959264570802182089245865966859024900658633311543991975887983738029473070407193073049464075326741442787211919654884490099950924759225540066860363840925799527017 : Int) * 1099511627776 < ((1691702910397 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24307850177376876992362688542067297925818587949591594097178399875098081765222096224562896864524459313842311458180339689697444573601470108035675665347262635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS002G028082F03AtanPositive.lo) = N3.frac (1691702910397) 1099511627776 := root129_rdn_cert (1691702910397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1691702910399 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3383308503930705842564564721712996492438506559370948320994735700149715224852279941567616748422067457583147626716217771673496345195305903826957005030779016168480067026943 rfl
  have hInt17 : (42605473169984449532908784762070719668157532244420097141657783587706810684189486789634469357273572709564074729853265681650835478031170841075917769961860339381755674381719 : Int) * 1099511627776 ≤ (1691702910399 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24307849836792271646682755345444305906073858405324411775586330194511182247174569015147546508192331723392981183103107536058285378270252902153959372159620983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS002G028082F03AtanPositive.hi) = N3.frac (1691702910399) 1099511627776 := root129_rup_cert (1691702910399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082F03AtanValue.lo = N3.frac (1691702910397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082F03AtanValue.hi = N3.frac (1691702910399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691702910397 : Int) * 1099511627776 = (1691702910397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082F03AtanPositive.lo) = q11EdgeS002G028082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691702910399 : Int) * 1099511627776 = (1691702910399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082F03AtanPositive.hi) = q11EdgeS002G028082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082F03 : EV := ⟨⟨((2664747828013 : Rat) / 549755813888), ((5329495656033 : Rat) / 1099511627776)⟩, ⟨((975024844477 : Rat) / 549755813888), ((1950049688955 : Rat) / 1099511627776)⟩, ⟨((1691702910397 : Rat) / 1099511627776), ((1691702910399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082F03AtU_exact : edge q11EdgeS002G028082F03U q11EdgeS002G028082Y = q11EdgeS002G028082F03 := by
  refine q11Edge082_exact q11EdgeS002G028082F03U q11EdgeS002G028082Y q11EdgeS002G028082F03LogArgument q11EdgeS002G028082F03AtanArgument q11EdgeS002G028082F03LogValue q11EdgeS002G028082F03AtanValue q11EdgeS002G028082F03
    q11EdgeS002G028082F03LogArgument_exact q11EdgeS002G028082F03AtanArgument_exact q11EdgeS002G028082F03LogValue_exact q11EdgeS002G028082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082F03U = N3.frac (463258276183839756981) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (463258276183839756981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 463258276183839756981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082F03LogValue.lo = N3.frac (975024844477) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G028082F03LogValue.hi = N3.frac (1950049688955) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (975024844477 : Int) * (549755813888 : Int) = (975024844477 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) = N3.frac (975024844477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1950049688955 : Int) * (1099511627776 : Int) = (1950049688955 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) = N3.frac (1950049688955) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082F03AtanValue.lo = N3.frac (1691702910397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082F03AtanValue.hi = N3.frac (1691702910399) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((975024844477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425269030589 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) - (1 : Rat)) = N3.frac (425269030589) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (463258276183839756981 : Int) * (425269030589 : Int) * (43248491484346143743525519360000 : Int) = (197009398025032759799027215291809 : Int) * 78668547729368845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) - (1 : Rat))) = N3.frac (197009398025032759799027215291809) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1691702910397 : Int) * (1081212287108653593588137984 : Int) = (315561091743517738385234375 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.lo) = N3.frac (315561091743517738385234375) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((197009398025032759799027215291809 : Int) * 1081212287108653593588137984 + (315561091743517738385234375 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (209631841694773469334436590291809 : Int) * 43248491484346143743525519360000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.lo)) = N3.frac (209631841694773469334436590291809) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1950049688955 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850538061179 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) - (1 : Rat)) = N3.frac (850538061179) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (463258276183839756981 : Int) * (850538061179 : Int) * (86496982968692287487051038720000 : Int) = (394018796050528777874238270340599 : Int) * 78668547729368845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) - (1 : Rat))) = N3.frac (394018796050528777874238270340599) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1691702910399 : Int) * (1081212287108653593588137984 : Int) = (315561091743890807545078125 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.hi) = N3.frac (315561091743890807545078125) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((394018796050528777874238270340599 : Int) * 1081212287108653593588137984 + (315561091743890807545078125 : Int) * 86496982968692287487051038720000) * (86496982968692287487051038720000 : Int) = (419263683390040042477844520340599 : Int) * 86496982968692287487051038720000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.hi)) = N3.frac (419263683390040042477844520340599) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5329495656026 : Int) * 43248491484346143743525519360000 ≤ (209631841694773469334436590291809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 897959421361432006548766326784 rfl
  have hInt80 : (209631841694773469334436590291809 : Int) * 1099511627776 < ((5329495656026 : Int)+1) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42350532062984711736976753033215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.lo))) = N3.frac (5329495656026) 1099511627776 := root129_rdn_cert (5329495656026 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86496982968692287487051038720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5329495656033 : Int)-1) * 86496982968692287487051038720000 < (419263683390040042477844520340599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24987392695192667420514869837823 rfl
  have hInt84 : (419263683390040042477844520340599 : Int) * 1099511627776 ≤ (5329495656033 : Int) * 86496982968692287487051038720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61509590273499620066536168882176 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.hi))) = N3.frac (5329495656033) 1099511627776 := root129_rup_cert (5329495656033 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082F03.g.lo = N3.frac (2664747828013) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5329495656026 : Int) * 549755813888 = (2664747828013 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.lo))) = q11EdgeS002G028082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082F03.g.hi = N3.frac (5329495656033) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5329495656033 : Int) * 1099511627776 = (5329495656033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082F03AtanValue.hi))) = q11EdgeS002G028082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082F03.l.lo = N3.frac (975024844477) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (975024844477 : Int) * 549755813888 = (975024844477 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.lo) = q11EdgeS002G028082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082F03.l.hi = N3.frac (1950049688955) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1950049688955 : Int) * 1099511627776 = (1950049688955 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082F03LogValue.hi) = q11EdgeS002G028082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082F03.a.lo = N3.frac (1691702910397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1691702910397 : Int) * 1099511627776 = (1691702910397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082F03AtanValue.lo = q11EdgeS002G028082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082F03.a.hi = N3.frac (1691702910399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1691702910399 : Int) * 1099511627776 = (1691702910399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082F03AtanValue.hi = q11EdgeS002G028082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082F03_exact : edge (q11EdgeS002G028082X + frequencyEdge 3) q11EdgeS002G028082Y = q11EdgeS002G028082F03 := by
  rw [q11EdgeS002G028082F03U_exact]
  exact q11EdgeS002G028082F03AtU_exact

end Li2Lean.P0.Q11Data
end
