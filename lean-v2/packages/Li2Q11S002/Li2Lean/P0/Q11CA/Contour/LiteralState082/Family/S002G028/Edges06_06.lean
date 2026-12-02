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
def q11EdgeS002G028082P06U : Rat := ((109249811401679954481 : Rat) / 78668547729368845000)
def q11EdgeS002G028082P06LogArgument : Rat := ((12158210248145073760461554513858231979361 : Rat) / 6188740401847984058415342056634025000000)
def q11EdgeS002G028082P06AtanArgument : Rat := ((109249811401679954481 : Rat) / 14922766393750000000)
theorem q11EdgeS002G028082P06U_exact : q11EdgeS002G028082X - pinnedEdge 6 = q11EdgeS002G028082P06U := by
  have hBridge1 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187918359131048799481 : Int) * 32 - (32 : Int) * 78668547729368845000) * (78668547729368845000 : Int) = (109249811401679954481 : Int) * 78668547729368845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G028082X - pinnedEdge 6) = N3.frac (109249811401679954481) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082P06U = N3.frac (109249811401679954481) (78668547729368845000) := rfl
  have hInt9 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109249811401679954481 : Int) * 78668547729368845000 = (109249811401679954481 : Int) * 78668547729368845000 := rfl
  have hBridge12 : (q11EdgeS002G028082X - pinnedEdge 6) = q11EdgeS002G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G028082P06LogArgument_exact : q11EdgeS002G028082P06U ^ 2 + q11EdgeS002G028082Y ^ 2 = q11EdgeS002G028082P06LogArgument := by
  have hBridge1 : q11EdgeS002G028082P06U = N3.frac (109249811401679954481) (78668547729368845000) := rfl
  have hInt2 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109249811401679954481 : Int) * (109249811401679954481 : Int) * (6188740401847984058415342056634025000000 : Int) = (11935521291302639380422492013858231979361 : Int) * 78668547729368845000 * 78668547729368845000 := rfl
  have hBridge6 : (q11EdgeS002G028082P06U * q11EdgeS002G028082P06U) = N3.frac (11935521291302639380422492013858231979361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06U ^ 2) = (q11EdgeS002G028082P06U * q11EdgeS002G028082P06U) := pow_two q11EdgeS002G028082P06U
  have hBridge8 : (q11EdgeS002G028082P06U ^ 2) = N3.frac (11935521291302639380422492013858231979361) (6188740401847984058415342056634025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11935521291302639380422492013858231979361 : Int) * 247549616073919362336613682265361 + (8907558273697375201562500000000 : Int) * 6188740401847984058415342056634025000000) * (6188740401847984058415342056634025000000 : Int) = (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 * 247549616073919362336613682265361 := rfl
  have hBridge21 : ((q11EdgeS002G028082P06U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G028082P06LogArgument = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := rfl
  have hInt23 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 = (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 := rfl
  have hBridge26 : ((q11EdgeS002G028082P06U ^ 2) + (q11EdgeS002G028082Y ^ 2)) = q11EdgeS002G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G028082P06AtanArgument_exact : q11EdgeS002G028082P06U / q11EdgeS002G028082Y = q11EdgeS002G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G028082P06U = N3.frac (109249811401679954481) (78668547729368845000) := rfl
  have hBridge2 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := rfl
  have hInt3 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2984553278750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109249811401679954481 : Int) * 15733709545873769 * (14922766393750000000 : Int) = (109249811401679954481 : Int) * 78668547729368845000 * (2984553278750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G028082P06U / q11EdgeS002G028082Y) = N3.frac (109249811401679954481) (14922766393750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G028082P06AtanArgument = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hInt10 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109249811401679954481 : Int) * 14922766393750000000 = (109249811401679954481 : Int) * 14922766393750000000 := rfl
  have hBridge13 : (q11EdgeS002G028082P06U / q11EdgeS002G028082Y) = q11EdgeS002G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G028082P06LogK : Int := 1
def q11EdgeS002G028082P06LogDown : Rat := ((1080033469879 : Rat) / 1099511627776)
def q11EdgeS002G028082P06LogUp : Rat := ((135004183735 : Rat) / 137438953472)
def q11EdgeS002G028082P06LogY : Rat := ((-19478157897 : Rat) / 2179545097655)
theorem q11EdgeS002G028082P06LogK_exact : logRed q11EdgeS002G028082P06LogArgument = q11EdgeS002G028082P06LogK := by
  have hBridge1 : q11EdgeS002G028082P06LogArgument = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := rfl
  have hInt2 : (6188740401847984058415342056634025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-496644276438396643124575156547252265759 : Int) * 12158210248145073760461554513858231979361 + (975692166643933794676848849538850159863 : Int) * 6188740401847984058415342056634025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G028082P06LogArgument.num = (12158210248145073760461554513858231979361 : Int) ∧ q11EdgeS002G028082P06LogArgument.den = (6188740401847984058415342056634025000000 : Nat) := N3.canonical hInt2 (-496644276438396643124575156547252265759) (975692166643933794676848849538850159863) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12158210248145073760461554513858231979361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12158210248145073760461554513858231979361 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12158210248145073760461554513858231979361 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (12158210248145073760461554513858231979361 : Int) * 1 * (12377480803695968116830684113268050000000 : Int) = (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G028082P06LogArgument / pow2z (1 : Int)) = N3.frac (12158210248145073760461554513858231979361) (12377480803695968116830684113268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12377480803695968116830684113268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12377480803695968116830684113268049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12158210248145073760461554513858231979361 : Int) * 3 ≤ (4 : Int) * 12377480803695968116830684113268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13035292470348651185938072911497504061917 rfl
  have hBridge42 : (q11EdgeS002G028082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12377480803695968116830684113268050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12377480803695968116830684113268049999999 rfl
  have hInt45 : (2 : Int) * 12377480803695968116830684113268050000000 ≤ (12158210248145073760461554513858231979361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11719669137043285047723295315038595938083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G028082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G028082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12158210248145073760461554513858231979361 : Int) - (Nat.log2 6188740401847984058415342056634025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G028082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G028082P06LogDown_exact : rdn (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK) = q11EdgeS002G028082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogArgument = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12377480803695968116830684113268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12158210248145073760461554513858231979361 : Int) * 1 * (12377480803695968116830684113268050000000 : Int) = (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK) = N3.frac (12158210248145073760461554513858231979361) (12377480803695968116830684113268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12377480803695968116830684113268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080033469879 : Int) * 12377480803695968116830684113268050000000 ≤ (12158210248145073760461554513858231979361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4364841977872289409372689796565596331136 rfl
  have hInt18 : (12158210248145073760461554513858231979361 : Int) * 1099511627776 < ((1080033469879 : Int)+1) * 12377480803695968116830684113268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8012638825823678707457994316702453668863 rfl
  have hBridge19 : (rdn (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK)) = N3.frac (1080033469879) 1099511627776 := root129_rdn_cert (1080033469879 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P06LogDown = N3.frac (1080033469879) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080033469879 : Int) * 1099511627776 = (1080033469879 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK)) = q11EdgeS002G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P06LogUp_exact : rup (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK) = q11EdgeS002G028082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogArgument = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := rfl
  have hInt10 : (6188740401847984058415342056634025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12377480803695968116830684113268050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12158210248145073760461554513858231979361 : Int) * 1 * (12377480803695968116830684113268050000000 : Int) = (12158210248145073760461554513858231979361 : Int) * 6188740401847984058415342056634025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK) = N3.frac (12158210248145073760461554513858231979361) (12377480803695968116830684113268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12377480803695968116830684113268050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080033469880 : Int)-1) * 12377480803695968116830684113268050000000 < (12158210248145073760461554513858231979361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4364841977872289409372689796565596331135 rfl
  have hInt18 : (12158210248145073760461554513858231979361 : Int) * 1099511627776 ≤ (1080033469880 : Int) * 12377480803695968116830684113268050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8012638825823678707457994316702453668864 rfl
  have hBridge19 : (rup (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK)) = N3.frac (1080033469880) 1099511627776 := root129_rup_cert (1080033469880 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G028082P06LogUp = N3.frac (135004183735) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080033469880 : Int) * 137438953472 = (135004183735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G028082P06LogArgument / pow2z q11EdgeS002G028082P06LogK)) = q11EdgeS002G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G028082P06LogY_exact : logCoordinate q11EdgeS002G028082P06LogDown = q11EdgeS002G028082P06LogY := by
  have hBridge1 : q11EdgeS002G028082P06LogDown = N3.frac (1080033469879) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1080033469879 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-19478157897 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G028082P06LogDown - (1 : Rat)) = N3.frac (-19478157897) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1080033469879 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2179545097655 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G028082P06LogDown + (1 : Rat)) = N3.frac (2179545097655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-19478157897 : Int) * 1099511627776 * (2179545097655 : Int) = (-19478157897 : Int) * 1099511627776 * (2179545097655 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G028082P06LogDown - (1 : Rat)) / (q11EdgeS002G028082P06LogDown + (1 : Rat))) = N3.frac (-19478157897) (2179545097655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G028082P06LogDown = ((q11EdgeS002G028082P06LogDown - (1 : Rat)) / (q11EdgeS002G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G028082P06LogDown = N3.frac (-19478157897) (2179545097655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt23 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-19478157897 : Int) * 2179545097655 = (-19478157897 : Int) * 2179545097655 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G028082P06LogDown = q11EdgeS002G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G028082P06LogH0 : Rat := ((16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788 : Rat) / 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375)
def q11EdgeS002G028082P06LogH1 : Rat := ((3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071 : Rat) / 10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125)
def q11EdgeS002G028082P06LogH2 : Rat := ((150088690792295903638606244833221294889747606966978502135527133332801574048 : Rat) / 750400642881348291731862516289311107640225407798088120527897745178824484375)
def q11EdgeS002G028082P06LogH3 : Rat := ((22567861966295058377259108690832489073906631784997 : Rat) / 157965220591590810075316308258021911747159281654375)
def q11EdgeS002G028082P06LogH4 : Rat := ((4750727249776992956604796 : Rat) / 42753751494407491378491225)
def q11EdgeS002G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P06LogP1 : Rat := ((379398635060463462609 : Rat) / 4750416832711943486499025)
def q11EdgeS002G028082P06LogP2 : Rat := ((143943324285742735366112107740669941086881 : Rat) / 22566460084512972867902329751145987392451325950625)
def q11EdgeS002G028082P06LogP3 : Rat := ((54611900760076455564835326445385410985973244258951862163932529 : Rat) / 107200091840192613104551788041330158234317915399726874361128249311260640625)
def q11EdgeS002G028082P06LogP4 : Rat := ((20719680606430494356549978304184297712765122696112414113429707566177771295590308161 : Rat) / 509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625)
def q11EdgeS002G028082P06LogP5 : Rat := ((7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049 : Rat) / 2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625)
def q11EdgeS002G028082P06LogP6 : Rat := ((2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841 : Rat) / 11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625)
theorem q11EdgeS002G028082P06LogH6_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 6 0 = q11EdgeS002G028082P06LogH6 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G028082P06LogH5_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 5 1 = q11EdgeS002G028082P06LogH5 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4750416832711943486499025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH6)) = q11EdgeS002G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 5 0 q11EdgeS002G028082P06LogH6 q11EdgeS002G028082P06LogH5 q11EdgeS002G028082P06LogH6_exact hBridge32
theorem q11EdgeS002G028082P06LogH4_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 4 2 = q11EdgeS002G028082P06LogH4 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH4 = N3.frac (4750727249776992956604796) (42753751494407491378491225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (1 : Int) * (4750416832711943486499025 : Int) = (34490785005496678419 : Int) * 4750416832711943486499025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH5) = N3.frac (34490785005496678419) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42753751494407491378491225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4750416832711943486499025 + (34490785005496678419 : Int) * 9) * (42753751494407491378491225 : Int) = (4750727249776992956604796 : Int) * 9 * 4750416832711943486499025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH5)) = N3.frac (4750727249776992956604796) (42753751494407491378491225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42753751494407491378491225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42753751494407491378491225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4750727249776992956604796 : Int) * 42753751494407491378491225 = (4750727249776992956604796 : Int) * 42753751494407491378491225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH5)) = q11EdgeS002G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 4 1 q11EdgeS002G028082P06LogH5 q11EdgeS002G028082P06LogH4 q11EdgeS002G028082P06LogH5_exact hBridge32
theorem q11EdgeS002G028082P06LogH3_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 3 3 = q11EdgeS002G028082P06LogH3 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH3 = N3.frac (22567861966295058377259108690832489073906631784997) (157965220591590810075316308258021911747159281654375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH4 = N3.frac (4750727249776992956604796) (42753751494407491378491225) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42753751494407491378491225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (4750727249776992956604796 : Int) * (22566460084512972867902329751145987392451325950625 : Int) = (200268826012215622396991383785954493615119196 : Int) * 4750416832711943486499025 * 42753751494407491378491225 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH4) = N3.frac (200268826012215622396991383785954493615119196) (22566460084512972867902329751145987392451325950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157965220591590810075316308258021911747159281654375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22566460084512972867902329751145987392451325950625 + (200268826012215622396991383785954493615119196 : Int) * 7) * (157965220591590810075316308258021911747159281654375 : Int) = (22567861966295058377259108690832489073906631784997 : Int) * 7 * 22566460084512972867902329751145987392451325950625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH4)) = N3.frac (22567861966295058377259108690832489073906631784997) (157965220591590810075316308258021911747159281654375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157965220591590810075316308258021911747159281654375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157965220591590810075316308258021911747159281654375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22567861966295058377259108690832489073906631784997 : Int) * 157965220591590810075316308258021911747159281654375 = (22567861966295058377259108690832489073906631784997 : Int) * 157965220591590810075316308258021911747159281654375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH4)) = q11EdgeS002G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 3 2 q11EdgeS002G028082P06LogH4 q11EdgeS002G028082P06LogH3 q11EdgeS002G028082P06LogH4_exact hBridge32
theorem q11EdgeS002G028082P06LogH2_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 2 4 = q11EdgeS002G028082P06LogH2 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH2 = N3.frac (150088690792295903638606244833221294889747606966978502135527133332801574048) (750400642881348291731862516289311107640225407798088120527897745178824484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH3 = N3.frac (22567861966295058377259108690832489073906631784997) (157965220591590810075316308258021911747159281654375) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157965220591590810075316308258021911747159281654375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (22567861966295058377259108690832489073906631784997 : Int) * (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) = (8562216026245292233741575359073361702525407360878029947584297036677173 : Int) * 4750416832711943486499025 * 157965220591590810075316308258021911747159281654375 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH3) = N3.frac (8562216026245292233741575359073361702525407360878029947584297036677173) (750400642881348291731862516289311107640225407798088120527897745178824484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 750400642881348291731862516289311107640225407798088120527897745178824484375 + (8562216026245292233741575359073361702525407360878029947584297036677173 : Int) * 5) * (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) = (150088690792295903638606244833221294889747606966978502135527133332801574048 : Int) * 5 * 750400642881348291731862516289311107640225407798088120527897745178824484375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH3)) = N3.frac (150088690792295903638606244833221294889747606966978502135527133332801574048) (750400642881348291731862516289311107640225407798088120527897745178824484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150088690792295903638606244833221294889747606966978502135527133332801574048 : Int) * 750400642881348291731862516289311107640225407798088120527897745178824484375 = (150088690792295903638606244833221294889747606966978502135527133332801574048 : Int) * 750400642881348291731862516289311107640225407798088120527897745178824484375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH3)) = q11EdgeS002G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 2 3 q11EdgeS002G028082P06LogH3 q11EdgeS002G028082P06LogH2 q11EdgeS002G028082P06LogH3_exact hBridge32
theorem q11EdgeS002G028082P06LogH1_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 1 5 = q11EdgeS002G028082P06LogH1 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH1 = N3.frac (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071) (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH2 = N3.frac (150088690792295903638606244833221294889747606966978502135527133332801574048) (750400642881348291731862516289311107640225407798088120527897745178824484375) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (750400642881348291731862516289311107640225407798088120527897745178824484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (150088690792295903638606244833221294889747606966978502135527133332801574048 : Int) * (3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375 : Int) = (56943444424609016300332488547116697667450092782376950995858711953506189396435430005667592771232 : Int) * 4750416832711943486499025 * 750400642881348291731862516289311107640225407798088120527897745178824484375 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH2) = N3.frac (56943444424609016300332488547116697667450092782376950995858711953506189396435430005667592771232) (3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375 + (56943444424609016300332488547116697667450092782376950995858711953506189396435430005667592771232 : Int) * 3) * (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 : Int) = (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071 : Int) * 3 * 3564715845221420753861542996100209675819927204181278651318676099062595285849307169075952919565234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH2)) = N3.frac (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071) (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071 : Int) * 10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 = (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071 : Int) * 10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH2)) = q11EdgeS002G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 1 4 q11EdgeS002G028082P06LogH2 q11EdgeS002G028082P06LogH1 q11EdgeS002G028082P06LogH2_exact hBridge32
theorem q11EdgeS002G028082P06LogH0_exact : hsum (q11EdgeS002G028082P06LogY ^ 2) 0 6 = q11EdgeS002G028082P06LogH0 := by
  have hBridge1 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt2 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge6 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge8 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G028082P06LogH0 = N3.frac (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788) (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G028082P06LogH1 = N3.frac (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071) (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125) := rfl
  have hInt19 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (379398635060463462609 : Int) * (3564886675554694580910443993565851025912929554459625782171663675198455804417496475365969922343548071 : Int) * (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) = (450837712950228128017347699510042072475757523965896963524152382243282083916170162018698809717292583728306945814434192413 : Int) * 4750416832711943486499025 * 10694147535664262261584628988300629027459781612543835953956028297187785857547921507227858758695703125 := rfl
  have hBridge23 : ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH1) = N3.frac (450837712950228128017347699510042072475757523965896963524152382243282083916170162018698809717292583728306945814434192413) (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 + (450837712950228128017347699510042072475757523965896963524152382243282083916170162018698809717292583728306945814434192413 : Int) * 1) * (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) = (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788 : Int) * 1 * 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH1)) = N3.frac (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788) (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788 : Int) * 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 = (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788 : Int) * 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G028082P06LogY ^ 2) * q11EdgeS002G028082P06LogH1)) = q11EdgeS002G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 0 5 q11EdgeS002G028082P06LogH1 q11EdgeS002G028082P06LogH0 q11EdgeS002G028082P06LogH1_exact hBridge32
theorem q11EdgeS002G028082P06LogP0_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P06LogP0 := by
  have hBridge1 : q11EdgeS002G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G028082P06LogP1_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P06LogP1 := by
  have hBridge1 : q11EdgeS002G028082P06LogP1 = N3.frac (379398635060463462609) (4750416832711943486499025) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (379398635060463462609 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 1 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP0 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (379398635060463462609 : Int) * 4750416832711943486499025 = (379398635060463462609 : Int) * 4750416832711943486499025 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP0 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 0 q11EdgeS002G028082P06LogP0 q11EdgeS002G028082P06LogP1 q11EdgeS002G028082P06LogP0_exact hBridge19
theorem q11EdgeS002G028082P06LogP2_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P06LogP2 := by
  have hBridge1 : q11EdgeS002G028082P06LogP2 = N3.frac (143943324285742735366112107740669941086881) (22566460084512972867902329751145987392451325950625) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP1 = N3.frac (379398635060463462609) (4750416832711943486499025) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (379398635060463462609 : Int) * (379398635060463462609 : Int) * (22566460084512972867902329751145987392451325950625 : Int) = (143943324285742735366112107740669941086881 : Int) * 4750416832711943486499025 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP1 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (143943324285742735366112107740669941086881) (22566460084512972867902329751145987392451325950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143943324285742735366112107740669941086881 : Int) * 22566460084512972867902329751145987392451325950625 = (143943324285742735366112107740669941086881 : Int) * 22566460084512972867902329751145987392451325950625 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP1 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 1 q11EdgeS002G028082P06LogP1 q11EdgeS002G028082P06LogP2 q11EdgeS002G028082P06LogP1_exact hBridge19
theorem q11EdgeS002G028082P06LogP3_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P06LogP3 := by
  have hBridge1 : q11EdgeS002G028082P06LogP3 = N3.frac (54611900760076455564835326445385410985973244258951862163932529) (107200091840192613104551788041330158234317915399726874361128249311260640625) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP2 = N3.frac (143943324285742735366112107740669941086881) (22566460084512972867902329751145987392451325950625) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (22566460084512972867902329751145987392451325950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107200091840192613104551788041330158234317915399726874361128249311260640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143943324285742735366112107740669941086881 : Int) * (379398635060463462609 : Int) * (107200091840192613104551788041330158234317915399726874361128249311260640625 : Int) = (54611900760076455564835326445385410985973244258951862163932529 : Int) * 22566460084512972867902329751145987392451325950625 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP2 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (54611900760076455564835326445385410985973244258951862163932529) (107200091840192613104551788041330158234317915399726874361128249311260640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107200091840192613104551788041330158234317915399726874361128249311260640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107200091840192613104551788041330158234317915399726874361128249311260640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54611900760076455564835326445385410985973244258951862163932529 : Int) * 107200091840192613104551788041330158234317915399726874361128249311260640625 = (54611900760076455564835326445385410985973244258951862163932529 : Int) * 107200091840192613104551788041330158234317915399726874361128249311260640625 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP2 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 2 q11EdgeS002G028082P06LogP2 q11EdgeS002G028082P06LogP3 q11EdgeS002G028082P06LogP2_exact hBridge19
theorem q11EdgeS002G028082P06LogP4_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P06LogP4 := by
  have hBridge1 : q11EdgeS002G028082P06LogP4 = N3.frac (20719680606430494356549978304184297712765122696112414113429707566177771295590308161) (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP3 = N3.frac (54611900760076455564835326445385410985973244258951862163932529) (107200091840192613104551788041330158234317915399726874361128249311260640625) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (107200091840192613104551788041330158234317915399726874361128249311260640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54611900760076455564835326445385410985973244258951862163932529 : Int) * (379398635060463462609 : Int) * (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 : Int) = (20719680606430494356549978304184297712765122696112414113429707566177771295590308161 : Int) * 107200091840192613104551788041330158234317915399726874361128249311260640625 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP3 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (20719680606430494356549978304184297712765122696112414113429707566177771295590308161) (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20719680606430494356549978304184297712765122696112414113429707566177771295590308161 : Int) * 509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 = (20719680606430494356549978304184297712765122696112414113429707566177771295590308161 : Int) * 509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP3 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 3 q11EdgeS002G028082P06LogP3 q11EdgeS002G028082P06LogP4 q11EdgeS002G028082P06LogP3_exact hBridge19
theorem q11EdgeS002G028082P06LogP5_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P06LogP5 := by
  have hBridge1 : q11EdgeS002G028082P06LogP5 = N3.frac (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049) (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP4 = N3.frac (20719680606430494356549978304184297712765122696112414113429707566177771295590308161) (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20719680606430494356549978304184297712765122696112414113429707566177771295590308161 : Int) * (379398635060463462609 : Int) * (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 : Int) = (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049 : Int) * 509245120745917250551648999442887096545703886311611235902668014151799326549901024153707559937890625 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP4 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049) (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049 : Int) * 2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 = (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049 : Int) * 2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP4 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 4 q11EdgeS002G028082P06LogP4 q11EdgeS002G028082P06LogP5 q11EdgeS002G028082P06LogP4_exact hBridge19
theorem q11EdgeS002G028082P06LogP6_exact : (q11EdgeS002G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P06LogP6 := by
  have hBridge1 : q11EdgeS002G028082P06LogP6 = N3.frac (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841) (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625) := rfl
  have hBridge2 : q11EdgeS002G028082P06LogP5 = N3.frac (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049) (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625) := rfl
  have hBridge3 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hInt4 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge8 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge10 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge9.trans hBridge8
  have hInt11 : (2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7861018540968485414867597718371782468091518139513267939325656439465099605066538503290638319075411052049 : Int) * (379398635060463462609 : Int) * (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 : Int) = (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841 : Int) * 2419126593567831449046179986314957253774638538188646128570512915566687343621172564552301494957129618200039710147224619140625 * 4750416832711943486499025 := rfl
  have hBridge15 : (q11EdgeS002G028082P06LogP5 * (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841) (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841 : Int) * 11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 = (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841 : Int) * 11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 := rfl
  have hBridge19 : (q11EdgeS002G028082P06LogP5 * (q11EdgeS002G028082P06LogY ^ 2)) = q11EdgeS002G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06LogY ^ 2) 5 q11EdgeS002G028082P06LogP5 q11EdgeS002G028082P06LogP6 q11EdgeS002G028082P06LogP5_exact hBridge19
def q11EdgeS002G028082P06LogPositive : QI := ⟨((185617657821 : Rat) / 274877906944), ((371235315643 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P06LogPositive_exact : logPos q11EdgeS002G028082P06LogArgument q11EdgeS002G028082P06LogK = q11EdgeS002G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G028082P06LogArgument q11EdgeS002G028082P06LogK q11EdgeS002G028082P06LogDown q11EdgeS002G028082P06LogUp q11EdgeS002G028082P06LogY q11EdgeS002G028082P06LogH0 q11EdgeS002G028082P06LogP6 q11EdgeS002G028082P06LogPositive
    q11EdgeS002G028082P06LogDown_exact q11EdgeS002G028082P06LogUp_exact q11EdgeS002G028082P06LogY_exact q11EdgeS002G028082P06LogH0_exact q11EdgeS002G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06LogDown = N3.frac (1080033469879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G028082P06LogUp = N3.frac (135004183735) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G028082P06LogY = N3.frac (-19478157897) (2179545097655) := rfl
  have hBridge7 : q11EdgeS002G028082P06LogH0 = N3.frac (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788) (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375) := rfl
  have hBridge8 : q11EdgeS002G028082P06LogP6 = N3.frac (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841) (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1080033469879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1080033469878 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2179545097655 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2179545097654 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-19478157897 : Int) * 1 < (0 : Int) * 2179545097655 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19478157896 rfl
  have hBridge16 : q11EdgeS002G028082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G028082P06LogY) = N3.frac (19478157897) (2179545097655) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19478157897) (2179545097655))
  have hInt18 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-19478157897 : Int) * (16934336992687770371451277251904210818494945524844488796957114561349054687432124122028129163509624619984006277976386768176788 : Int) * (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) = (-329849689824580525716006319354914462241820156829334489157378250563474780533490895118966395722350999027247095897063335108089011474294836 : Int) * 2179545097655 * 16933886154974820143323259904204700776422469767320522899993590408966811405348207951866110464699907327400277971030572333984375 := rfl
  have hBridge22 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0) = N3.frac (-329849689824580525716006319354914462241820156829334489157378250563474780533490895118966395722350999027247095897063335108089011474294836) (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-329849689824580525716006319354914462241820156829334489157378250563474780533490895118966395722350999027247095897063335108089011474294836 : Int) * (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) = (-659699379649161051432012638709828924483640313658668978314756501126949561066981790237932791444701998054494191794126670216178022948589672 : Int) * 1 * 36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) = N3.frac (-659699379649161051432012638709828924483640313658668978314756501126949561066981790237932791444701998054494191794126670216178022948589672) (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25047026451468053070594579180286346080497971765851493619210747761636057250799529383379365921594187821861277057263085303724349792934783414631097828315540771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19478157897 : Int) * (2982459704628439345038679032608577538241279018829206663187922595120834229103261914254812504286677748676463280711870064335841 : Int) * (25047026451468053070594579180286346080497971765851493619210747761636057250799529383379365921594187821861277057263085303724349792934783414631097828315540771484375 : Int) = (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 2179545097655 * 11491859690545730870595115499941658434992311375391343723285858499895870671845857242806263176648592851371704716607943953153333859932217652285400390625 := rfl
  have hBridge32 : ((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) = N3.frac (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377) (25047026451468053070594579180286346080497971765851493619210747761636057250799529383379365921594187821861277057263085303724349792934783414631097828315540771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2179545097655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-19478157897 : Int) * (-19478157897 : Int) * (4750416832711943486499025 : Int) = (379398635060463462609 : Int) * 2179545097655 * 2179545097655 := rfl
  have hBridge37 : (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) = N3.frac (379398635060463462609) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G028082P06LogY ^ 2) = (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogY) := pow_two q11EdgeS002G028082P06LogY
  have hBridge39 : (q11EdgeS002G028082P06LogY ^ 2) = N3.frac (379398635060463462609) (4750416832711943486499025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4750416832711943486499025 - (379398635060463462609 : Int) * 1) * (4750416832711943486499025 : Int) = (4750037434076883023036416 : Int) * 1 * 4750416832711943486499025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2)) = N3.frac (4750037434076883023036416) (4750416832711943486499025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25047026451468053070594579180286346080497971765851493619210747761636057250799529383379365921594187821861277057263085303724349792934783414631097828315540771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4750416832711943486499025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25045026035929237019132917765138185103651969098284917313485713501400366719515842679288988744903043560762469429616559714343529639559336089184743142195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4750037434076883023036416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 4750416832711943486499025 * (25045026035929237019132917765138185103651969098284917313485713501400366719515842679288988744903043560762469429616559714343529639559336089184743142195200000000000 : Int) = (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 25047026451468053070594579180286346080497971765851493619210747761636057250799529383379365921594187821861277057263085303724349792934783414631097828315540771484375 * (4750037434076883023036416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))) = N3.frac (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377) (25045026035929237019132917765138185103651969098284917313485713501400366719515842679288988744903043560762469429616559714343529639559336089184743142195200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25045026035929237019132917765138185103651969098284917313485713501400366719515842679288988744903043560762469429616559714343529639559336089184743142195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) = (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 1 * 25045026035929237019132917765138185103651969098284917313485713501400366719515842679288988744903043560762469429616559714343529639559336089184743142195200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2)))) = N3.frac (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377) (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G028082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G028082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135004183735 : Int) * 1099511627776 - (1080033469879 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080033469879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1080033469879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1080033469879 : Int) = (1 : Int) * 1099511627776 * (1080033469879 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) / q11EdgeS002G028082P06LogDown) = N3.frac (1) (1080033469879) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-659699379649161051432012638709828924483640313658668978314756501126949561066981790237932791444701998054494191794126670216178022948589672 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 - (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625) * (2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000 : Int) = (-44765667836725892337136227811279356988836330873681857563222310455083791199531627117983712333718021808319433440849713054134639797518777649099719834120948250069 : Int) * 36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) = N3.frac (-44765667836725892337136227811279356988836330873681857563222310455083791199531627117983712333718021808319433440849713054134639797518777649099719834120948250069) (2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G028082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-44765667836725892337136227811279356988836330873681857563222310455083791199531627117983712333718021808319433440849713054134639797518777649099719834120948250069 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000) * (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Int) = (82579260280700758051940641102342549473028925619202816162910379337679543769304608656491882869785502440440601605774414560376585721908824772727533885182510317712256311583 : Int) * 2504502603592923701913291776513818510365196909828491731348571350140036671951584267928898874490304356076246942961655971434352963955933608918474314219520000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogK : Rat) * L2.lo)) = N3.frac (82579260280700758051940641102342549473028925619202816162910379337679543769304608656491882869785502440440601605774414560376585721908824772727533885182510317712256311583) (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-659699379649161051432012638709828924483640313658668978314756501126949561066981790237932791444701998054494191794126670216178022948589672 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 + (58092821048192723279350653769453085086431188411988523460818853691177610908835608283601713050625898542276634549228439675281059434286377 : Int) * 36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625) * (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) = (-223828339183629461685681022870754688558735095667101748909941379413042132020611213952211179313368291370380600000822464018876114434324789788619248608485872677591 : Int) * 36908168553323246833345555604142780498857766190550894211752193806785640352123627689729269272269376946168088907643974038664515884619140625 * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) = N3.frac (-223828339183629461685681022870754688558735095667101748909941379413042132020611213952211179313368291370380600000822464018876114434324789788619248608485872677591) (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080033469879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-223828339183629461685681022870754688558735095667101748909941379413042132020611213952211179313368291370380600000822464018876114434324789788619248608485872677591 : Int) * 1080033469879 + (1 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000) * (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) = (-223828339172034901547310903390745200204961910616982385534835141617346123151571812392820905113504172760579479548354291630147338541659216468199648634085872677591 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 * 1080033469879 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) / q11EdgeS002G028082P06LogDown)) = N3.frac (-223828339172034901547310903390745200204961910616982385534835141617346123151571812392820905113504172760579479548354291630147338541659216468199648634085872677591) (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G028082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-223828339172034901547310903390745200204961910616982385534835141617346123151571812392820905113504172760579479548354291630147338541659216468199648634085872677591 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000) * (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Int) = (82579260280813986178414203101205988957880353379300433299952394915875005600386924866919596150203899487517380727144978968783881573087955159782911964833863214366029471457 : Int) * 12522513017964618509566458882569092551825984549142458656742856750700183359757921339644494372451521780381234714808279857171764819779668044592371571097600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) / q11EdgeS002G028082P06LogDown)) + ((q11EdgeS002G028082P06LogK : Rat) * L2.hi)) = N3.frac (82579260280813986178414203101205988957880353379300433299952394915875005600386924866919596150203899487517380727144978968783881573087955159782911964833863214366029471457) (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742470631284 : Int) * 122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 ≤ (82579260280700758051940641102342549473028925619202816162910379337679543769304608656491882869785502440440601605774414560376585721908824772727533885182510317712256311583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69140960774909463408798723331340767516263609876792382494604087573899488401266258722320116663743853503800207375462575975509659138187013474872133057717861534354173329408 rfl
  have hInt115 : (82579260280700758051940641102342549473028925619202816162910379337679543769304608656491882869785502440440601605774414560376585721908824772727533885182510317712256311583 : Int) * 1099511627776 < ((742470631284 : Int)+1) * 122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53149205416151264223686226693748026935162020485926940325150372882156989721369691860145648692228038882735287886337032004683356679973807273100245566282138465645826670591 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogK : Rat) * L2.lo))) = N3.frac (742470631284) 1099511627776 := root129_rdn_cert (742470631284 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742470631286 : Int)-1) * 122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 < (82579260280813986178414203101205988957880353379300433299952394915875005600386924866919596150203899487517380727144978968783881573087955159782911964833863214366029471457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71346436232821687775510383229316203087442618521972473760491677707238058654357082274098834875833075306625052893419288919693744151429864539467760394120692039675000389631 rfl
  have hInt119 : (82579260280813986178414203101205988957880353379300433299952394915875005600386924866919596150203899487517380727144978968783881573087955159782911964833863214366029471457 : Int) * 1099511627776 ≤ (742470631286 : Int) * 122290166191060727632484950025088794451425630362719322819754460456056478122635950582465765355971892386535495261799607980193015818160820747972378624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50943729958239039856974566795772591363983011840746849059262782748818419468278868308366930480138817079910442368380319060499271666730956208504618229879307960324999610368 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) / q11EdgeS002G028082P06LogDown)) + ((q11EdgeS002G028082P06LogK : Rat) * L2.hi))) = N3.frac (742470631286) 1099511627776 := root129_rup_cert (742470631286 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G028082P06LogPositive.lo = N3.frac (185617657821) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G028082P06LogPositive.hi = N3.frac (371235315643) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742470631284 : Int) * 274877906944 = (185617657821 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogK : Rat) * L2.lo))) = q11EdgeS002G028082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742470631286 : Int) * 549755813888 = (371235315643 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G028082P06LogY * q11EdgeS002G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G028082P06LogY) * q11EdgeS002G028082P06LogP6) / ((1 : Rat) - (q11EdgeS002G028082P06LogY ^ 2))))) + ((q11EdgeS002G028082P06LogUp - q11EdgeS002G028082P06LogDown) / q11EdgeS002G028082P06LogDown)) + ((q11EdgeS002G028082P06LogK : Rat) * L2.hi))) = q11EdgeS002G028082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G028082P06LogValue : QI := ⟨((185617657821 : Rat) / 274877906944), ((371235315643 : Rat) / 549755813888)⟩
theorem q11EdgeS002G028082P06LogValue_exact : logI q11EdgeS002G028082P06LogArgument = q11EdgeS002G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G028082P06LogArgument q11EdgeS002G028082P06LogK q11EdgeS002G028082P06LogPositive q11EdgeS002G028082P06LogValue q11EdgeS002G028082P06LogK_exact q11EdgeS002G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06LogArgument = N3.frac (12158210248145073760461554513858231979361) (6188740401847984058415342056634025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6188740401847984058415342056634025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6188740401847984058415342056634024999999 rfl
  have hInt7 : (0 : Int) * 6188740401847984058415342056634025000000 < (12158210248145073760461554513858231979361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12158210248145073760461554513858231979360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P06LogPositive.lo = N3.frac (185617657821) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G028082P06LogPositive.hi = N3.frac (371235315643) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G028082P06LogValue.lo = N3.frac (185617657821) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G028082P06LogValue.hi = N3.frac (371235315643) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (185617657821 : Int) * 274877906944 = (185617657821 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G028082P06LogPositive.lo = q11EdgeS002G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (371235315643 : Int) * 549755813888 = (371235315643 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G028082P06LogPositive.hi = q11EdgeS002G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G028082P06AtanMagnitude : Rat := ((109249811401679954481 : Rat) / 14922766393750000000)
def q11EdgeS002G028082P06AtanReduced : Rat := ((14922766393750000000 : Rat) / 109249811401679954481)
def q11EdgeS002G028082P06AtanRatio : Rat := ((-49558745826679954481 : Rat) / 451922012000469817924)
def q11EdgeS002G028082P06AtanDown : Rat := ((-60287412261 : Rat) / 549755813888)
def q11EdgeS002G028082P06AtanUp : Rat := ((-120574824521 : Rat) / 1099511627776)
def q11EdgeS002G028082P06AtanIndex : Nat := 1
theorem q11EdgeS002G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G028082P06AtanArgument = q11EdgeS002G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G028082P06AtanArgument = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (0 : Int) * 14922766393750000000 ≤ (109249811401679954481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109249811401679954481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G028082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G028082P06AtanMagnitude = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109249811401679954481 : Int) * 14922766393750000000 = (109249811401679954481 : Int) * 14922766393750000000 := rfl
  have hBridge11 : q11EdgeS002G028082P06AtanArgument = q11EdgeS002G028082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G028082P06AtanMagnitude = q11EdgeS002G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G028082P06AtanMagnitude = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt5 : (1 : Int) * 14922766393750000000 < (109249811401679954481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94327045007929954480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14922766393750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14922766393750000000 * (109249811401679954481 : Int) = (14922766393750000000 : Int) * 1 * (109249811401679954481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G028082P06AtanMagnitude) = N3.frac (14922766393750000000) (109249811401679954481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G028082P06AtanReduced = N3.frac (14922766393750000000) (109249811401679954481) := rfl
  have hInt14 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14922766393750000000 : Int) * 109249811401679954481 = (14922766393750000000 : Int) * 109249811401679954481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G028082P06AtanMagnitude) = q11EdgeS002G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G028082P06AtanIndex_exact : atIdx q11EdgeS002G028082P06AtanReduced = q11EdgeS002G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G028082P06AtanReduced = N3.frac (14922766393750000000) (109249811401679954481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (109249811401679954481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109249811401679954480 rfl
  have hInt12 : (1 : Int) * 109249811401679954481 ≤ (14922766393750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10132319748320045519 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G028082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (109249811401679954481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109249811401679954480 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (14922766393750000000 : Int) * 8 < (3 : Int) * 109249811401679954481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208367303055039863442 rfl
  have hBridge25 : q11EdgeS002G028082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G028082P06AtanIndex]
theorem q11EdgeS002G028082P06AtanRatio_exact : (q11EdgeS002G028082P06AtanReduced - (q11EdgeS002G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G028082P06AtanReduced * ((q11EdgeS002G028082P06AtanIndex : Rat) / 4)) = q11EdgeS002G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G028082P06AtanReduced = N3.frac (14922766393750000000) (109249811401679954481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G028082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G028082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G028082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436999245606719817924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14922766393750000000 : Int) * 4 - (1 : Int) * 109249811401679954481) * (436999245606719817924 : Int) = (-49558745826679954481 : Int) * 109249811401679954481 * 4 := rfl
  have hBridge16 : (q11EdgeS002G028082P06AtanReduced - ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-49558745826679954481) (436999245606719817924) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14922766393750000000 : Int) * (1 : Int) * (109249811401679954481 : Int) = (3730691598437500000 : Int) * 109249811401679954481 * 4 := rfl
  have hBridge22 : (q11EdgeS002G028082P06AtanReduced * ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3730691598437500000) (109249811401679954481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 109249811401679954481 + (3730691598437500000 : Int) * 1) * (109249811401679954481 : Int) = (112980503000117454481 : Int) * 1 * 109249811401679954481 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G028082P06AtanReduced * ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (112980503000117454481) (109249811401679954481) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (436999245606719817924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (109249811401679954481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451922012000469817924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112980503000117454481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-49558745826679954481 : Int) * 109249811401679954481 * (451922012000469817924 : Int) = (-49558745826679954481 : Int) * 436999245606719817924 * (112980503000117454481 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G028082P06AtanReduced - ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P06AtanReduced * ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-49558745826679954481) (451922012000469817924) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G028082P06AtanRatio = N3.frac (-49558745826679954481) (451922012000469817924) := rfl
  have hInt35 : (451922012000469817924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (451922012000469817924 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-49558745826679954481 : Int) * 451922012000469817924 = (-49558745826679954481 : Int) * 451922012000469817924 := rfl
  have hBridge38 : ((q11EdgeS002G028082P06AtanReduced - ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G028082P06AtanReduced * ((q11EdgeS002G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G028082P06AtanDown_exact : rdn q11EdgeS002G028082P06AtanRatio = q11EdgeS002G028082P06AtanDown := by
  have hBridge1 : q11EdgeS002G028082P06AtanRatio = N3.frac (-49558745826679954481) (451922012000469817924) := rfl
  have hInt2 : 0 < (451922012000469817924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-120574824522 : Int) * 451922012000469817924 ≤ (-49558745826679954481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155902956549695068072 rfl
  have hInt4 : (-49558745826679954481 : Int) * 1099511627776 < ((-120574824522 : Int)+1) * 451922012000469817924 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296019055450774749851 rfl
  have hBridge5 : (rdn q11EdgeS002G028082P06AtanRatio) = N3.frac (-120574824522) 1099511627776 := root129_rdn_cert (-120574824522 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120574824522 : Int) * 549755813888 = (-60287412261 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G028082P06AtanRatio) = q11EdgeS002G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G028082P06AtanUp_exact : rup q11EdgeS002G028082P06AtanRatio = q11EdgeS002G028082P06AtanUp := by
  have hBridge1 : q11EdgeS002G028082P06AtanRatio = N3.frac (-49558745826679954481) (451922012000469817924) := rfl
  have hInt2 : 0 < (451922012000469817924 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-120574824521 : Int)-1) * 451922012000469817924 < (-49558745826679954481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155902956549695068071 rfl
  have hInt4 : (-49558745826679954481 : Int) * 1099511627776 ≤ (-120574824521 : Int) * 451922012000469817924 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 296019055450774749852 rfl
  have hBridge5 : (rup q11EdgeS002G028082P06AtanRatio) = N3.frac (-120574824521) 1099511627776 := root129_rup_cert (-120574824521 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G028082P06AtanUp = N3.frac (-120574824521) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-120574824521 : Int) * 1099511627776 = (-120574824521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G028082P06AtanRatio) = q11EdgeS002G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G028082P06AtanH0 : Rat := ((967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G028082P06AtanH1 : Rat := ((3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G028082P06AtanH2 : Rat := ((2107647215314019216399762036628542934535557152153990244204942301949179013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G028082P06AtanH3 : Rat := ((995476722628134263087502699979328132610996047511 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G028082P06AtanH4 : Rat := ((3291834855246080272252895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G028082P06AtanP1 : Rat := ((3634572077127773132121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G028082P06AtanP2 : Rat := ((13210114183836895245411962743926010521958641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G028082P06AtanP3 : Rat := ((48013112148243121846293269849744238631872659760138014608190607561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G028082P06AtanP4 : Rat := ((174507116750008720991904063094602326745653527804687963198327472444602640745642914566881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G028082P06AtanP5 : Rat := ((634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G028082P06AtanP6 : Rat := ((2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G028082P06AtanH6_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 6 0 = q11EdgeS002G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G028082P06AtanH5_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 5 1 = q11EdgeS002G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3634572077127773132121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH6)) = q11EdgeS002G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 5 0 q11EdgeS002G028082P06AtanH6 q11EdgeS002G028082P06AtanH5 q11EdgeS002G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91b92bc0fd736a23 : q11EdgeS002G028082P06AtanH4 = N3.frac (3291834855246080272252895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanH4_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 4 2 = q11EdgeS002G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH4 = N3.frac (3291834855246080272252895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91b92bc0fd736a23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3634572077127773132121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3634572077127773132121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH5) = N3.frac (-3634572077127773132121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3634572077127773132121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3291834855246080272252895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH5)) = N3.frac (3291834855246080272252895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3291834855246080272252895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3291834855246080272252895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH5)) = q11EdgeS002G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 4 1 q11EdgeS002G028082P06AtanH5 q11EdgeS002G028082P06AtanH4 q11EdgeS002G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d870f11c49abeaa5 : q11EdgeS002G028082P06AtanH3 = N3.frac (995476722628134263087502699979328132610996047511) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanH3_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 3 3 = q11EdgeS002G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH3 = N3.frac (995476722628134263087502699979328132610996047511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d870f11c49abeaa5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH4 = N3.frac (3291834855246080272252895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91b92bc0fd736a23
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3634572077127773132121 : Int) * (3291834855246080272252895 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1329379005265927596790088930445206200351082255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH4) = N3.frac (-1329379005265927596790088930445206200351082255) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1329379005265927596790088930445206200351082255 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (995476722628134263087502699979328132610996047511 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH4)) = N3.frac (995476722628134263087502699979328132610996047511) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (995476722628134263087502699979328132610996047511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (995476722628134263087502699979328132610996047511 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH4)) = q11EdgeS002G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 3 2 q11EdgeS002G028082P06AtanH4 q11EdgeS002G028082P06AtanH3 q11EdgeS002G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e0ef72162075486 : q11EdgeS002G028082P06AtanH2 = N3.frac (2107647215314019216399762036628542934535557152153990244204942301949179013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanH2_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 2 4 = q11EdgeS002G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH2 = N3.frac (2107647215314019216399762036628542934535557152153990244204942301949179013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e0ef72162075486
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH3 = N3.frac (995476722628134263087502699979328132610996047511) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d870f11c49abeaa5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3634572077127773132121 : Int) * (995476722628134263087502699979328132610996047511 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3618131899494886026028553790556180963876882254897762957023031796200831 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH3) = N3.frac (-3618131899494886026028553790556180963876882254897762957023031796200831) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3618131899494886026028553790556180963876882254897762957023031796200831 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2107647215314019216399762036628542934535557152153990244204942301949179013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH3)) = N3.frac (2107647215314019216399762036628542934535557152153990244204942301949179013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2107647215314019216399762036628542934535557152153990244204942301949179013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2107647215314019216399762036628542934535557152153990244204942301949179013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH3)) = q11EdgeS002G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 2 3 q11EdgeS002G028082P06AtanH3 q11EdgeS002G028082P06AtanH2 q11EdgeS002G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3a3446afdb94a38 : q11EdgeS002G028082P06AtanH1 = N3.frac (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanH1_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 1 5 = q11EdgeS002G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH1 = N3.frac (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3a3446afdb94a38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH2 = N3.frac (2107647215314019216399762036628542934535557152153990244204942301949179013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7e0ef72162075486
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3634572077127773132121 : Int) * (2107647215314019216399762036628542934535557152153990244204942301949179013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-7660395717216441716674771479615333055717673846630666143492212651270731861072354326855529376573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH2) = N3.frac (-7660395717216441716674771479615333055717673846630666143492212651270731861072354326855529376573) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-7660395717216441716674771479615333055717673846630666143492212651270731861072354326855529376573 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH2)) = N3.frac (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH2)) = q11EdgeS002G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 1 4 q11EdgeS002G028082P06AtanH2 q11EdgeS002G028082P06AtanH1 q11EdgeS002G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_74bdff34dbce5d04 : q11EdgeS002G028082P06AtanH0 = N3.frac (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanH0_exact : hsum (-q11EdgeS002G028082P06AtanDown ^ 2) 0 6 = q11EdgeS002G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge8 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (-3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G028082P06AtanH0 = N3.frac (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_74bdff34dbce5d04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G028082P06AtanH1 = N3.frac (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a3a3446afdb94a38
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3634572077127773132121 : Int) * (3189343066088781853451863798355206985684570576535542831372691405060072938891574389202403737927241 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3863965750795788160154335794528682030248471903960684054950509605938224977989581811042092273625344868288839540992669387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH1) = N3.frac (-3863965750795788160154335794528682030248471903960684054950509605938224977989581811042092273625344868288839540992669387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3863965750795788160154335794528682030248471903960684054950509605938224977989581811042092273625344868288839540992669387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH1)) = N3.frac (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G028082P06AtanDown ^ 2)) * q11EdgeS002G028082P06AtanH1)) = q11EdgeS002G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G028082P06AtanDown ^ 2) 0 5 q11EdgeS002G028082P06AtanH1 q11EdgeS002G028082P06AtanH0 q11EdgeS002G028082P06AtanH1_exact hBridge33
theorem q11EdgeS002G028082P06AtanP0_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4f1b7f62a9af9137 : q11EdgeS002G028082P06AtanP1 = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP1_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP1 = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f1b7f62a9af9137
  have hBridge2 : q11EdgeS002G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP0 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3634572077127773132121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3634572077127773132121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP0 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 0 q11EdgeS002G028082P06AtanP0 q11EdgeS002G028082P06AtanP1 q11EdgeS002G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e3f442458a1b9aa : q11EdgeS002G028082P06AtanP2 = N3.frac (13210114183836895245411962743926010521958641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP2_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP2 = N3.frac (13210114183836895245411962743926010521958641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e3f442458a1b9aa
  have hBridge2 : q11EdgeS002G028082P06AtanP1 = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4f1b7f62a9af9137
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3634572077127773132121 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13210114183836895245411962743926010521958641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP1 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (13210114183836895245411962743926010521958641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13210114183836895245411962743926010521958641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13210114183836895245411962743926010521958641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP1 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 1 q11EdgeS002G028082P06AtanP1 q11EdgeS002G028082P06AtanP2 q11EdgeS002G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68bf59d3029bbc0c : q11EdgeS002G028082P06AtanP3 = N3.frac (48013112148243121846293269849744238631872659760138014608190607561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP3_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP3 = N3.frac (48013112148243121846293269849744238631872659760138014608190607561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68bf59d3029bbc0c
  have hBridge2 : q11EdgeS002G028082P06AtanP2 = N3.frac (13210114183836895245411962743926010521958641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e3f442458a1b9aa
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13210114183836895245411962743926010521958641 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (48013112148243121846293269849744238631872659760138014608190607561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP2 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (48013112148243121846293269849744238631872659760138014608190607561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48013112148243121846293269849744238631872659760138014608190607561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (48013112148243121846293269849744238631872659760138014608190607561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP2 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 2 q11EdgeS002G028082P06AtanP2 q11EdgeS002G028082P06AtanP3 q11EdgeS002G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d9a050177e897fc8 : q11EdgeS002G028082P06AtanP4 = N3.frac (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP4_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP4 = N3.frac (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9a050177e897fc8
  have hBridge2 : q11EdgeS002G028082P06AtanP3 = N3.frac (48013112148243121846293269849744238631872659760138014608190607561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_68bf59d3029bbc0c
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48013112148243121846293269849744238631872659760138014608190607561 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP3 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP3 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 3 q11EdgeS002G028082P06AtanP3 q11EdgeS002G028082P06AtanP4 q11EdgeS002G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07c66213db275ec5 : q11EdgeS002G028082P06AtanP5 = N3.frac (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP5_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP5 = N3.frac (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07c66213db275ec5
  have hBridge2 : q11EdgeS002G028082P06AtanP4 = N3.frac (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d9a050177e897fc8
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174507116750008720991904063094602326745653527804687963198327472444602640745642914566881 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP4 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP4 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 4 q11EdgeS002G028082P06AtanP4 q11EdgeS002G028082P06AtanP5 q11EdgeS002G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f0f7171dcfd26813 : q11EdgeS002G028082P06AtanP6 = N3.frac (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanP6_exact : (q11EdgeS002G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G028082P06AtanP6 = N3.frac (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0f7171dcfd26813
  have hBridge2 : q11EdgeS002G028082P06AtanP5 = N3.frac (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07c66213db275ec5
  have hBridge3 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-60287412261 : Int) * (-60287412261 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3634572077127773132121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G028082P06AtanDown ^ 2) = (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanDown) := pow_two q11EdgeS002G028082P06AtanDown
  have hBridge10 : (q11EdgeS002G028082P06AtanDown ^ 2) = N3.frac (3634572077127773132121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634258693799658007708211887221688610234125936492688380909322786654057969277464396767020761659878601503884601 : Int) * (3634572077127773132121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G028082P06AtanP5 * (q11EdgeS002G028082P06AtanDown ^ 2)) = N3.frac (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G028082P06AtanP5 * (q11EdgeS002G028082P06AtanDown ^ 2)) = q11EdgeS002G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G028082P06AtanDown ^ 2) 5 q11EdgeS002G028082P06AtanP5 q11EdgeS002G028082P06AtanP6 q11EdgeS002G028082P06AtanP5_exact hBridge19
def q11EdgeS002G028082P06AtanSeries : QI := ⟨((-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261 : Rat) / (5005 * 2 ^ 507)), ((-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G028082P06AtanShifted : QI := ⟨((27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283 : Rat) / (477313995361328125 * 2 ^ 507)), ((27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P06AtanPositive : QI := ⟨((286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Rat) / (477313995361328125 * 2 ^ 507)), ((286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G028082P06AtanValue : QI := ⟨((1577846884003 : Rat) / 1099511627776), ((1577846884005 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5d05b055f4e4905a : q11EdgeS002G028082P06AtanSeries.lo = N3.frac (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_715280f148b3803e : q11EdgeS002G028082P06AtanSeries.hi = N3.frac (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanSeries_exact : atser q11EdgeS002G028082P06AtanRatio = q11EdgeS002G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G028082P06AtanRatio q11EdgeS002G028082P06AtanDown q11EdgeS002G028082P06AtanUp q11EdgeS002G028082P06AtanH0 q11EdgeS002G028082P06AtanP6 q11EdgeS002G028082P06AtanSeries
    q11EdgeS002G028082P06AtanDown_exact q11EdgeS002G028082P06AtanUp_exact q11EdgeS002G028082P06AtanH0_exact q11EdgeS002G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06AtanDown = N3.frac (-60287412261) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G028082P06AtanUp = N3.frac (-120574824521) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G028082P06AtanH0 = N3.frac (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_74bdff34dbce5d04
  have hBridge7 : q11EdgeS002G028082P06AtanP6 = N3.frac (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f0f7171dcfd26813
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-60287412261 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60287412260 rfl
  have hBridge11 : q11EdgeS002G028082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-60287412261 : Int) * (967001466928364179630401212273009962126916303720307921843295439874676359471701687654205428246738976521186474140167276853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-58298016093702048651723056493137124470105399607028491722030919222545951857421111806818536663095207106389968567345280119138533694633 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) = N3.frac (-58298016093702048651723056493137124470105399607028491722030919222545951857421111806818536663095207106389968567345280119138533694633) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G028082P06AtanDown) = N3.frac (60287412261) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-60287412261) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (60287412261 : Int) * (2305258938159771246847474275018939525428530131689966349941797597197075828414980806280345152084253045270946897639662833418310368721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) = N3.frac (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat)) = N3.frac (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-58298016093702048651723056493137124470105399607028491722030919222545951857421111806818536663095207106389968567345280119138533694633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) - (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat))) = N3.frac (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-58298016093702048651723056493137124470105399607028491722030919222545951857421111806818536663095207106389968567345280119138533694633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (138978095973193233844147678204658900752537488740453621976158545097639328531332046056625346125076106746494272063841321063329045065133846288181 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-229053424885899665570610515437637572744591330868674597234284751476996229708992325205329732037934766678821096285515867129635986550605995504865395597999298891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) + (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat))) = N3.frac (-229053424885899665570610515437637572744591330868674597234284751476996229708992325205329732037934766678821096285515867129635986550605995504865395597999298891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-120574824521 : Int) * 549755813888 - (-60287412261 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G028082P06AtanUp - q11EdgeS002G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-229053424885899665570610515437637572744591330868674597234284751476996229708992325205329732037934766678821096285515867129635986550605995504865395597999298891 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) + (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P06AtanUp - q11EdgeS002G028082P06AtanDown)) = N3.frac (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G028082P06AtanSeries.lo = N3.frac (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d05b055f4e4905a
  have hBridge53 : q11EdgeS002G028082P06AtanSeries.hi = N3.frac (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_715280f148b3803e
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) - (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat))) = q11EdgeS002G028082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G028082P06AtanDown * q11EdgeS002G028082P06AtanH0) + (((-q11EdgeS002G028082P06AtanDown) * q11EdgeS002G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G028082P06AtanUp - q11EdgeS002G028082P06AtanDown)) = q11EdgeS002G028082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d77c603eb9fd75cd : q11EdgeS002G028082P06AtanShifted.lo = N3.frac (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2d83d19cb467f8c : q11EdgeS002G028082P06AtanShifted.hi = N3.frac (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanShifted_exact : atanS q11EdgeS002G028082P06AtanReduced = q11EdgeS002G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G028082P06AtanReduced q11EdgeS002G028082P06AtanRatio q11EdgeS002G028082P06AtanIndex q11EdgeS002G028082P06AtanSeries q11EdgeS002G028082P06AtanShifted
    q11EdgeS002G028082P06AtanIndex_exact q11EdgeS002G028082P06AtanRatio_exact q11EdgeS002G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G028082P06AtanSeries.lo = N3.frac (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5d05b055f4e4905a
  have hBridge9 : q11EdgeS002G028082P06AtanSeries.hi = N3.frac (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_715280f148b3803e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-229053424886006678704509874227697566456808918222254051100614900765917871788717507488298857713398368195337404887710667719125144367824758869565548659641198261 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G028082P06AtanSeries.lo) = N3.frac (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-229053424883992396101087622234748791722238450331532051616116028257995975731584490054842314199958432200570024835850958219691816610714428473825986678570834251 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G028082P06AtanSeries.hi) = N3.frac (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G028082P06AtanShifted.lo = N3.frac (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d77c603eb9fd75cd
  have hBridge21 : q11EdgeS002G028082P06AtanShifted.hi = N3.frac (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2d83d19cb467f8c
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G028082P06AtanSeries.lo) = q11EdgeS002G028082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G028082P06AtanSeries.hi) = q11EdgeS002G028082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G028082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_189b239e51ced709 : q11EdgeS002G028082P06AtanPositive.lo = N3.frac (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_799b292010062f06 : q11EdgeS002G028082P06AtanPositive.hi = N3.frac (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G028082P06AtanPositive_exact : atanP q11EdgeS002G028082P06AtanMagnitude = q11EdgeS002G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G028082P06AtanMagnitude q11EdgeS002G028082P06AtanReduced q11EdgeS002G028082P06AtanShifted q11EdgeS002G028082P06AtanPositive
    q11EdgeS002G028082P06AtanReduced_exact q11EdgeS002G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06AtanMagnitude = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (1 : Int) * 14922766393750000000 < (109249811401679954481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94327045007929954480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G028082P06AtanShifted.lo = N3.frac (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d77c603eb9fd75cd
  have hBridge24 : q11EdgeS002G028082P06AtanShifted.hi = N3.frac (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2d83d19cb467f8c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (27149462249036030275084675858020440088057589416724468414338246795488540136332602488852106333091333282467239221873919000625063829685884508552871938390340081755601100945061 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P06AtanShifted.hi) = N3.frac (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (27149462248843933316197920686146017691418626901325177783401527699431034136710050666421423404615255496169611166706239788254418702604081132972823199191896092344116499368283 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P06AtanShifted.lo) = N3.frac (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G028082P06AtanPositive.lo = N3.frac (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_189b239e51ced709
  have hBridge46 : q11EdgeS002G028082P06AtanPositive.hi = N3.frac (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_799b292010062f06
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G028082P06AtanShifted.hi) = q11EdgeS002G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G028082P06AtanShifted.lo) = q11EdgeS002G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G028082P06AtanValue_exact : atanI q11EdgeS002G028082P06AtanArgument = q11EdgeS002G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G028082P06AtanArgument q11EdgeS002G028082P06AtanMagnitude q11EdgeS002G028082P06AtanPositive q11EdgeS002G028082P06AtanValue
    q11EdgeS002G028082P06AtanMagnitude_exact q11EdgeS002G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06AtanArgument = N3.frac (109249811401679954481) (14922766393750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14922766393750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14922766393749999999 rfl
  have hInt7 : (0 : Int) * 14922766393750000000 ≤ (109249811401679954481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109249811401679954481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G028082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G028082P06AtanPositive.lo = N3.frac (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_189b239e51ced709
  have hBridge10 : q11EdgeS002G028082P06AtanPositive.hi = N3.frac (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_799b292010062f06
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1577846884003 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 123514443789451465726252232997545134706905129806959507139508468410344808429260416530433068198818174347894861854034053183918591155268188537964595862384772440225656428560384 rfl
  have hInt13 : (286996764129822706296814312692671270753541705477100490324374078598834066664132643450392223469695767296507869637688975617569234340069596386183236079982800979218315453581659 : Int) * 1099511627776 < ((1577846884003 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 76477255337992260584978411931924271504573061604729204669132563051095006646489048156954221987841375292488290661327740705255387958649736171897577972879227559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G028082P06AtanPositive.lo) = N3.frac (1577846884003) 1099511627776 := root129_rdn_cert (1577846884003 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1577846884005 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134735585717869260535972862407873747166824384290081629956870957065400256856343043712081241208207468101070370281681656044160196458166598851634687984327371359772639003410431 rfl
  have hInt17 : (286996764130014803256701026360182911781736821217147127986368188651950016222798400430130105473550592406242434143789952578141795229728208731209154714750834592179110924334757 : Int) * 1099511627776 ≤ (1577846884005 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 65256113409574465775257782521595659044653807121607081851770074396039558219406420975306048978452081539312782233680137845013782655751325858227485850936628640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G028082P06AtanPositive.hi) = N3.frac (1577846884005) 1099511627776 := root129_rup_cert (1577846884005 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G028082P06AtanValue.lo = N3.frac (1577846884003) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G028082P06AtanValue.hi = N3.frac (1577846884005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1577846884003 : Int) * 1099511627776 = (1577846884003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G028082P06AtanPositive.lo) = q11EdgeS002G028082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1577846884005 : Int) * 1099511627776 = (1577846884005 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G028082P06AtanPositive.hi) = q11EdgeS002G028082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G028082P06 : EV := ⟨⟨((-356039426879 : Rat) / 549755813888), ((-712078853755 : Rat) / 1099511627776)⟩, ⟨((185617657821 : Rat) / 549755813888), ((371235315643 : Rat) / 1099511627776)⟩, ⟨((1577846884003 : Rat) / 1099511627776), ((1577846884005 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G028082P06AtU_exact : edge q11EdgeS002G028082P06U q11EdgeS002G028082Y = q11EdgeS002G028082P06 := by
  refine q11Edge082_exact q11EdgeS002G028082P06U q11EdgeS002G028082Y q11EdgeS002G028082P06LogArgument q11EdgeS002G028082P06AtanArgument q11EdgeS002G028082P06LogValue q11EdgeS002G028082P06AtanValue q11EdgeS002G028082P06
    q11EdgeS002G028082P06LogArgument_exact q11EdgeS002G028082P06AtanArgument_exact q11EdgeS002G028082P06LogValue_exact q11EdgeS002G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G028082P06U = N3.frac (109249811401679954481) (78668547729368845000) := rfl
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
  have hInt18 : (0 : Int) * 78668547729368845000 ≤ (109249811401679954481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109249811401679954481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G028082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15733709545873769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15733709545873768 rfl
  have hInt22 : (0 : Int) * 15733709545873769 ≤ (2984553278750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2984553278750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G028082P06LogValue.lo = N3.frac (185617657821) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G028082P06LogValue.hi = N3.frac (371235315643) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (185617657821 : Int) * (549755813888 : Int) = (185617657821 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) = N3.frac (185617657821) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (371235315643 : Int) * (1099511627776 : Int) = (371235315643 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) = N3.frac (371235315643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G028082P06AtanValue.lo = N3.frac (1577846884003) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G028082P06AtanValue.hi = N3.frac (1577846884005) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((185617657821 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-364138156067 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-364138156067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109249811401679954481 : Int) * (-364138156067 : Int) * (43248491484346143743525519360000 : Int) = (-39782024874475251290787833986227 : Int) * 78668547729368845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (-39782024874475251290787833986227) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2984553278750000 : Int) * (1577846884003 : Int) * (1081212287108653593588137984 : Int) = (294323005688539035927265625 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.lo) = N3.frac (294323005688539035927265625) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43248491484346143743525519360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-39782024874475251290787833986227 : Int) * 1081212287108653593588137984 + (294323005688539035927265625 : Int) * 43248491484346143743525519360000) * (43248491484346143743525519360000 : Int) = (-28009104646933689853697208986227 : Int) * 43248491484346143743525519360000 * 1081212287108653593588137984 := rfl
  have hBridge57 : ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.lo)) = N3.frac (-28009104646933689853697208986227) (43248491484346143743525519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((371235315643 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728276312133 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-728276312133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78668547729368845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109249811401679954481 : Int) * (-728276312133 : Int) * (86496982968692287487051038720000 : Int) = (-79564049748841252770173988017973 : Int) * 78668547729368845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (-79564049748841252770173988017973) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15733709545873769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2984553278750000 : Int) * (1577846884005 : Int) * (1081212287108653593588137984 : Int) = (294323005688912105087109375 : Int) * 15733709545873769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.hi) = N3.frac (294323005688912105087109375) (1081212287108653593588137984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081212287108653593588137984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86496982968692287487051038720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79564049748841252770173988017973 : Int) * 1081212287108653593588137984 + (294323005688912105087109375 : Int) * 86496982968692287487051038720000) * (86496982968692287487051038720000 : Int) = (-56018209293728284363205238017973 : Int) * 86496982968692287487051038720000 * 1081212287108653593588137984 := rfl
  have hBridge77 : ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.hi)) = N3.frac (-56018209293728284363205238017973) (86496982968692287487051038720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43248491484346143743525519360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-712078853758 : Int) * 43248491484346143743525519360000 ≤ (-28009104646933689853697208986227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37438938824601415415934220238848 rfl
  have hInt80 : (-28009104646933689853697208986227 : Int) * 1099511627776 < ((-712078853758 : Int)+1) * 43248491484346143743525519360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5809552659744728327591299121151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.lo))) = N3.frac (-712078853758) 1099511627776 := root129_rdn_cert (-712078853758 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86496982968692287487051038720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-712078853755 : Int)-1) * 86496982968692287487051038720000 < (-56018209293728284363205238017973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54820860017326490495760258301951 rfl
  have hInt84 : (-56018209293728284363205238017973 : Int) * 1099511627776 ≤ (-712078853755 : Int) * 86496982968692287487051038720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31676122951365796991290780418048 rfl
  have hBridge85 : (rup ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.hi))) = N3.frac (-712078853755) 1099511627776 := root129_rup_cert (-712078853755 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G028082P06.g.lo = N3.frac (-356039426879) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-712078853758 : Int) * 549755813888 = (-356039426879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.lo))) = q11EdgeS002G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G028082P06.g.hi = N3.frac (-712078853755) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-712078853755 : Int) * 1099511627776 = (-712078853755 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G028082Y * q11EdgeS002G028082P06AtanValue.hi))) = q11EdgeS002G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G028082P06.l.lo = N3.frac (185617657821) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (185617657821 : Int) * 549755813888 = (185617657821 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.lo) = q11EdgeS002G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G028082P06.l.hi = N3.frac (371235315643) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (371235315643 : Int) * 1099511627776 = (371235315643 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G028082P06LogValue.hi) = q11EdgeS002G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G028082P06.a.lo = N3.frac (1577846884003) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1577846884003 : Int) * 1099511627776 = (1577846884003 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G028082P06AtanValue.lo = q11EdgeS002G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G028082P06.a.hi = N3.frac (1577846884005) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1577846884005 : Int) * 1099511627776 = (1577846884005 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G028082P06AtanValue.hi = q11EdgeS002G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G028082P06_exact : edge (q11EdgeS002G028082X - pinnedEdge 6) q11EdgeS002G028082Y = q11EdgeS002G028082P06 := by
  rw [q11EdgeS002G028082P06U_exact]
  exact q11EdgeS002G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
